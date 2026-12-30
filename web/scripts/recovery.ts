// Offline staging only. No account service or network client. See web/RECOVERY.md for the trust boundary.
import { isDeepStrictEqual } from "node:util";
import type { PGlite, Transaction } from "@electric-sql/pglite";
import { z } from "zod";
import { instant, key, readCopy, subject, type Copy } from "./nightly-copy.ts";

const whole = z.int().nonnegative();
const loss = z.strictObject({
  reader: subject, createdAt: instant, life: whole, head: whole, id: key, version: z.int().positive(),
});
const proof = z.strictObject({
  digest: z.string(), captured: whole, through: whole, expires: whole, losses: z.array(loss).min(1).max(10_000),
});
export type Evidence = z.infer<typeof proof>;

/**
 * The authority must authenticate the digest at capture, confirm each exact loss, account continuity
 * and complete erasure coverage through a freeze held until commit. Never take this from an export,
 * an operator flag or the rolled-back database. There is no such provider in the account service yet.
 */
interface Stage {
  readonly db: PGlite;
  evidence(): Promise<Evidence | null>;
}

type Scope = { createdAt: string; life: number; head: number; papers: Map<string, number>; versions: Set<number> };
type Approval = { evidence: Evidence; readers: Map<string, Scope> };

async function current(copy: Copy, stage: Stage): Promise<Approval | null> {
  try {
    const e = proof.parse(await stage.evidence());
    const now = Date.now();
    if (e.digest !== copy.digest || now - copy.made >= 30 * 86_400_000) return null;
    if (e.captured < copy.made || e.through <= e.captured || e.through > now || e.expires <= now || e.expires - e.through > 300_000) return null;

    const readers = new Map<string, Scope>();
    for (const { reader, createdAt, life, head, id, version } of e.losses) {
      const group = readers.get(reader) ?? { createdAt, life, head, papers: new Map(), versions: new Set<number>() };
      if (group.createdAt !== createdAt || group.life !== life || group.head !== head || group.papers.has(id) || group.versions.has(version)) return null;
      group.papers.set(id, version);
      group.versions.add(version);
      readers.set(reader, group);
    }
    return { evidence: e, readers };
  } catch {
    return null;
  }
}

type Destination = { version: number; life: number; account: string; revision: string; size: number; high: number; present: string[] };

async function select(tx: Transaction, copy: Copy, { evidence, readers }: Approval) {
  const changes = [];
  let preserved = 0;
  for (const [reader, group] of readers) {
    const r = copy.readers.get(reader);
    if (!r || r.createdAt !== group.createdAt || r.life !== group.life) continue;
    // Compare the full Postgres instant. A JS Date would silently discard microseconds.
    const { rows } = await tx.query<Destination>(`
      select r.version, r.life, u.xmin::text as account, r.xmin::text as revision,
        (select coalesce(sum(size), 0) from study_papers where reader = r.reader) as size,
        (select coalesce(max(version), 0) from study_papers where reader = r.reader) as high,
        array(select id from study_papers where reader = r.reader and id = any($3::text[]) order by id) as present
      from study_readers r join neon_auth."user" u on u.id::text = r.reader
      where r.reader = $1 and u."createdAt" = $2::timestamptz`, [reader, r.createdAt, [...group.papers.keys()]]);
    const d = rows[0];
    if (rows.length !== 1 || d.life !== r.life || d.version < r.version || d.high > d.version || d.size < 0) continue;
    const present = new Set(d.present);
    const add = [];
    let size = d.size;
    for (const [id, version] of group.papers) {
      const p = r.papers.get(id);
      if (!p || p.body === null || p.version !== version || Date.parse(p.stored) > evidence.captured) continue;
      // Includes null bodies. Never overwrite or remove a deletion marker.
      if (present.has(p.id)) {
        preserved++;
        continue;
      }
      if (group.head !== d.version) continue;
      size += p.size;
      add.push(p);
    }
    if (add.length && size <= 100_000_000 && Number.isSafeInteger(d.version + add.length)) changes.push({ reader, d, add });
  }
  return { changes, preserved };
}

/** A plan exposes counts only. Keep the validated rows and all authority material private to apply. */
export async function prepareRecovery(bytes: Buffer, stage?: Stage) {
  const copy = readCopy(bytes);
  const approved = stage && await current(copy, stage);
  try {
    const db = approved && stage?.db;
    const plan = db && approved ? await db.transaction(async (tx) => {
      await tx.exec("set transaction read only");
      return select(tx, copy, approved);
    }) : { changes: [], preserved: 0 };
    const recoverable = plan.changes.reduce((n, c) => n + c.add.length, 0);
    const { counts } = copy;
    const summary = {
      counts, recoverable, preserved: plan.preserved,
      quarantined: { papers: counts.study_papers - recoverable - plan.preserved, reviews: counts.study_reviews },
    };

    let applied = false;
    async function apply() {
      if (!stage) throw new Error("Write refused. No independent recovery authority is configured.");
      if (applied || !approved || !db || !recoverable) return 0;
      try {
        const written = await db.transaction(async (tx) => {
          // This is a private, isolated stage. Block even inserts into gaps until the whole batch commits.
          await tx.exec('lock table neon_auth."user", study_readers, study_papers in share row exclusive mode');
          const fresh = await current(copy, stage);
          if (!fresh || !isDeepStrictEqual(fresh.evidence, approved.evidence) || !isDeepStrictEqual(await select(tx, copy, fresh), plan)) throw new Error();
          for (const { reader, d, add } of plan.changes) {
            // Publish above all existing cursors. Changing life here would re-offer stale work from every device.
            let version = d.version;
            for (const p of add) {
              const inserted = await tx.query(`insert into study_papers (reader, id, version, body, size, stored)
                values ($1, $2, $3, $4::json, $5, $6)`, [reader, p.id, ++version, JSON.stringify(p.body), p.size, p.stored]);
              if (inserted.affectedRows !== 1) throw new Error();
            }
            const result = await tx.query("update study_readers set version = $1 where reader = $2 and version = $3 and life = $4", [version, reader, d.version, d.life]);
            if (result.affectedRows !== 1) throw new Error();
          }
          if (!isDeepStrictEqual((await current(copy, stage))?.evidence, approved.evidence)) throw new Error();
          return recoverable;
        });
        applied = true;
        return written;
      } catch {
        throw new Error("Recovery interrupted or state changed. Verify the stage before retrying.");
      }
    }
    return { summary, apply };
  } catch {
    throw new Error("Cannot verify recovery destination.");
  }
}
