// The v1 stream in lib/account/nightly.ts. All checks precede any access to a destination.
import { createHash } from "node:crypto";
import { isDeepStrictEqual } from "node:util";
import { gunzipSync } from "node:zlib";
import { z } from "zod";
import type { Counts } from "../lib/account/nightly.ts";
import { readPaper, VERSION } from "../lib/study/backup.ts";

export const PACKED = 16_000_000;
const PLAIN = 64_000_000;
const ROWS = 100_000;
const whole = z.int().nonnegative();
export const key = z.string().min(1).max(500).regex(/^[^\x00-\x1f]+$/);
export const subject = z.string().regex(/^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/);
export const instant = z.iso.datetime({ offset: true }).max(32).refine((s) => !/\.\d{7}/.test(s) && Number.isFinite(Date.parse(s)));
const header = z.strictObject({ file: z.literal("arche-nightly"), v: z.literal(1), made: z.iso.datetime({ precision: 3 }) });
const end = z.strictObject({ end: z.literal(true), counts: z.strictObject({ user: whole, study_readers: whole, study_papers: whole, study_reviews: whole }) });

// Strip all other provider fields at the boundary, including the address. No auth row is ever imported.
const user = z.object({ id: subject, createdAt: instant });
const reader = z.strictObject({ reader: subject, version: whole, life: whole });
const paper = z.strictObject({
  reader: subject, id: key, version: z.int().positive(), body: z.unknown(), size: whole.max(16_000_000), stored: instant, upto: whole,
});
const remark = z.strictObject({ kind: z.enum(["error", "gap", "unclear", "slip"]), quote: z.string(), text: z.string(), fix: z.string().optional() });
const used = z.strictObject({ model: key, input: whole, output: whole, cached: whole.optional(), written: whole.optional() });
const review = z.strictObject({
  id: z.uuid().lowercase(), reader: subject, asked: instant, exercise: key.nullable(), source: z.string().min(1).max(12_000).nullable(),
  remarks: z.array(remark).nullable(), outcome: z.enum(["none", "gap", "error", "unsure"]).nullable(), disputed: z.boolean(), used: used.nullable(),
});
const entry = z.discriminatedUnion("table", [
  z.strictObject({ table: z.literal("user"), row: user }),
  z.strictObject({ table: z.literal("study_readers"), row: reader }),
  z.strictObject({ table: z.literal("study_papers"), row: paper }),
  z.strictObject({ table: z.literal("study_reviews"), row: review }),
]);

type Row = z.infer<typeof paper>;
type Reader = z.infer<typeof reader> & { createdAt: string; papers: Map<string, Row>; versions: Set<number> };
export interface Copy {
  made: number;
  digest: string;
  counts: Counts;
  readers: Map<string, Reader>;
}

function requireValid(ok: unknown): asserts ok {
  if (!ok) throw new Error();
}

function parse(line: string): unknown {
  requireValid(line.length <= 16_001_000);
  const x = JSON.parse(line);
  // v1 writes compact JSON. Refuse ambiguous keys (JSON.parse alone takes the last) and rounded numbers.
  requireValid(JSON.stringify(x) === line);
  return x;
}

export function readCopy(bytes: Buffer): Copy {
  try {
    requireValid(bytes.length <= PACKED);
    // With info, zlib also reports how much of the input it consumed. It otherwise accepts a hidden tail after a zero byte.
    const { buffer, engine } = gunzipSync(bytes, { info: true, maxOutputLength: PLAIN }) as unknown as { buffer: Buffer; engine: { bytesWritten: number } };
    requireValid(engine.bytesWritten === bytes.length);
    const text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(buffer);
    const lines = text.split("\n", ROWS + 4);
    requireValid(lines.length <= ROWS + 3 && lines.pop() === "");
    const made = Date.parse(header.parse(parse(lines.shift()!)).made);
    const { counts } = end.parse(parse(lines.pop()!));
    const seen: Counts = { user: 0, study_readers: 0, study_papers: 0, study_reviews: 0 };
    const users = new Map<string, string>();
    const readers = new Map<string, Reader>();
    const reviews = new Set<string>();
    let upto = 0, batch = 0;
    for (const line of lines) {
      const { table, row } = entry.parse(parse(line));
      seen[table]++;
      switch (table) {
        case "user":
          requireValid(!users.has(row.id) && Date.parse(row.createdAt) <= made);
          users.set(row.id, row.createdAt);
          break;
        case "study_readers": {
          const createdAt = users.get(row.reader);
          requireValid(createdAt && !readers.has(row.reader));
          readers.set(row.reader, { ...row, createdAt, papers: new Map(), versions: new Set() });
          break;
        }
        case "study_papers": {
          const r = readers.get(row.reader);
          requireValid(r && !r.papers.has(row.id) && !r.versions.has(row.version) && row.version <= r.version);
          // The export starts a new query after either limit. The crossing row belongs to the old batch.
          if (batch === 1000 || upto > 8_000_000) batch = upto = 0;
          batch++;
          upto += row.size;
          requireValid(row.upto === upto);
          if (row.body === null) requireValid(row.size === 0);
          else {
            const { paper, lost } = readPaper(row.body);
            requireValid(paper && !lost && paper.id === row.id && paper.v === VERSION && isDeepStrictEqual(paper, row.body));
            requireValid(whole.safeParse(paper.made).success && whole.safeParse(paper.changed).success && JSON.stringify(paper).length === row.size);
          }
          r.papers.set(row.id, row);
          r.versions.add(row.version);
          break;
        }
        case "study_reviews":
          requireValid(users.has(row.reader) && !reviews.has(row.id));
          requireValid((row.exercise === null) === (row.source === null) && (row.remarks === null) === (row.outcome === null));
          requireValid(row.source !== null || row.outcome === null);
          reviews.add(row.id);
          break;
      }
    }
    requireValid(isDeepStrictEqual(counts, seen));
    return { made, digest: createHash("sha256").update(bytes).digest("hex"), counts, readers };
  } catch {
    // Decompression, JSON and schema errors can contain fragments of a reader's work.
    throw new Error("Invalid nightly copy.");
  }
}
