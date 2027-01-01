import { timingSafeEqual } from "node:crypto";
import { gzipSync } from "node:zlib";
import { del, list, put } from "@vercel/blob";
import { missing, ready, sql } from "../../../lib/account/server";
import { nightly } from "../../../lib/account/nightly";

export const dynamic = "force-dynamic";
export const maxDuration = 300;

/** Days a copy is kept. The privacy notice names this number. */
const KEPT = 30;
const FOLDER = "nightly/";
const say = (status: number, body: object) => Response.json(body, { status, headers: { "cache-control": "no-store" } });
/** The outcome also goes into the log, because nobody sees the answer: numbers and names of settings, nothing of what was copied. */
const done = (status: number, body: object) => (console.log("nightly", status, JSON.stringify(body)), say(status, body));

function allowed(request: Request) {
  const secret = process.env.CRON_SECRET;
  if (!secret || secret.length < 16) return false;
  const [a, b] = [request.headers.get("authorization") ?? "", `Bearer ${secret}`].map((s) => Buffer.from(s));
  return a.length === b.length && timingSafeEqual(a, b);
}

/** Vercel asks for this every night (vercel.json). It puts a copy of all accounts into the private store. */
export async function GET(request: Request) {
  if (!allowed(request)) return say(401, { why: "Only the nightly schedule may ask for this, and only once CRON_SECRET is set." });
  if (missing().length) return done(501, { missing: missing() });
  if (!process.env.BLOB_STORE_ID && !process.env.BLOB_READ_WRITE_TOKEN) return done(501, { missing: ["BLOB_STORE_ID"] });
  try {
    await ready();
    // Packed piece by piece, so that only the packed form is ever held as a whole. Joined, the pieces are one gzip file.
    const packed: Buffer[] = [];
    let wait = "";
    const lines = nightly(sql());
    let step = await lines.next();
    for (; !step.done; step = await lines.next()) {
      wait += step.value;
      if (wait.length > 1_000_000) (packed.push(gzipSync(wait)), (wait = ""));
    }
    packed.push(gzipSync(wait));
    const file = Buffer.concat(packed);
    const name = `${FOLDER}${new Date().toISOString().slice(0, 10)}.jsonl.gz`;
    await put(name, file, { access: "private", allowOverwrite: true, contentType: "application/gzip" });

    // Only now, with tonight's safe, are the oldest thrown away.
    const old: string[] = [];
    let cursor: string | undefined;
    do {
      const page = await list({ prefix: FOLDER, cursor });
      old.push(...page.blobs.filter((b) => Date.now() - new Date(b.uploadedAt).getTime() > KEPT * 86_400_000).map((b) => b.pathname));
      cursor = page.hasMore ? page.cursor : undefined;
    } while (cursor);
    if (old.length) await del(old);
    return done(200, { name, bytes: file.length, rows: step.value, thrownAway: old.length });
  } catch (e) {
    // The kind of error, and nothing of what was copied.
    console.error("nightly", e instanceof Error ? `${e.name} ${"code" in e ? e.code : ""}` : "unknown");
    return say(500, { why: "failed" });
  }
}
