import "server-only";
// Accounts and the database. Both are set up by the owner (SETUP.md, part 2) and reach us as
// environment variables; where one is missing, as on a laptop, the site works without accounts.
import { createHmac } from "node:crypto";
import { createNeonAuth } from "@neon/auth/next/server";
import { neon, neonConfig, type NeonQueryFunction } from "@neondatabase/serverless";

const NEEDED = ["DATABASE_URL", "NEON_AUTH_BASE_URL"];
/** The names of the settings that are missing or cannot be right. Never their values. */
export const missing = (): string[] => NEEDED.filter((n) => !process.env[n]);

/**
 * Signs the cookie that remembers who is signed in. NEON_AUTH_COOKIE_SECRET sets it; without that it
 * is derived from the address of the database, which holds a password and is known only to the server.
 * When it changes, the short-lived copy of the session is asked for again and nobody is signed out.
 */
const secret = () => {
  const own = process.env.NEON_AUTH_COOKIE_SECRET;
  return own && own.length >= 32 ? own : createHmac("sha256", process.env.DATABASE_URL!).update("arche session cookie").digest("hex");
};

let made: ReturnType<typeof createNeonAuth> | null = null;
/** Made at the first use and not when the site is built, which must also work without the settings. */
export const auth = () => (made ??= createNeonAuth({ baseUrl: process.env.NEON_AUTH_BASE_URL!, cookies: { secret: secret() } }));

/** A page elsewhere cannot write into an account by way of the reader's browser. */
export const foreign = (r: Request) => !["same-origin", null].includes(r.headers.get("sec-fetch-site"));

export async function reader(): Promise<{ id: string; email: string } | null> {
  if (missing().length) return null;
  const { data, error } = await auth().getSession();
  // Being out of reach is not the same as being signed out.
  if (error && ![401, 403].includes(error.status)) throw new Error("The accounts do not answer.");
  return data?.user ? { id: data.user.id, email: data.user.email } : null;
}

// Only the tests set this: their database stands on this machine.
if (process.env.ARCHE_TEST_SQL) neonConfig.fetchEndpoint = process.env.ARCHE_TEST_SQL;
let asked: NeonQueryFunction<false, false> | null = null;
export const sql = () => (asked ??= neon(process.env.DATABASE_URL!));

/**
 * Two statements about deleting an account. A request can have passed the sign-in check before the account went, and another
 * device is taken for signed in for some minutes after. So whoever adds a row for a reader begins the transaction with
 * `staying` and adds it only where `exists` holds, and the deletion begins with `leaving`, which waits for them.
 */
const about = (reader: string) => `account ${reader}`;
export const staying = (reader: string) => sql()`select pg_advisory_xact_lock_shared(hashtextextended(${about(reader)}, 0))`;
export const leaving = (reader: string) => sql()`select pg_advisory_xact_lock(hashtextextended(${about(reader)}, 0))`;
export const exists = (reader: string) => sql()`exists (select 1 from neon_auth."user" where id::text = ${reader})`;

let tables: Promise<unknown> | null = null;
/** The tables, made at the first use. `body` is null for a record that was thrown away. */
export const ready = () =>
  (tables ??= sql()
    .transaction([
      sql()`select pg_advisory_xact_lock(7381)`,
      sql()`create table if not exists study_readers (reader text primary key, version bigint not null)`,
      // Changed only when a copy is brought back: browsers then no longer trust what they remember of the account.
      sql()`alter table study_readers add column if not exists life bigint not null default 0`,
      sql()`create table if not exists study_papers (
        reader text not null references study_readers on delete cascade, id text not null,
        version bigint not null, body json, size int not null, stored timestamptz not null default now(),
        primary key (reader, id))`,
      sql()`create index if not exists study_papers_news on study_papers (reader, version)`,
      // `outcome` is null while the model reads and when it gave no review; the row still counts for the daily limit.
      sql()`create table if not exists study_reviews (
        id uuid primary key default gen_random_uuid(), reader text not null, asked timestamptz not null default now(),
        exercise text, source text, remarks json, outcome text, disputed boolean not null default false, used json)`,
      sql()`create index if not exists study_reviews_last on study_reviews (reader, asked)`,
      // Counts for the daily limit. Neither the pictures nor what was read is kept here.
      sql()`create table if not exists study_handwriting (
        id uuid primary key default gen_random_uuid(), reader text not null, asked timestamptz not null default now(), used json)`,
      sql()`create index if not exists study_handwriting_last on study_handwriting (reader, asked)`,
      // The assistants that a reader let in: lib/account/assistants.ts.
      sql()`create table if not exists study_assistants (
        reader text not null, client text not null, name text not null, since timestamptz not null default now(), seen timestamptz,
        primary key (reader, client))`,
      // `sender` only counts the reports of one day, and is taken away with the next day's first report.
      sql()`create table if not exists study_reports (
        id uuid primary key default gen_random_uuid(), sent timestamptz not null default now(),
        page text not null, quote text not null, said text not null, sender text, done boolean not null default false)`,
      // Who may comment on the live site as an editor, beside those named in EDITORS: lib/account/editors.ts.
      sql()`create table if not exists study_editors (email text primary key, since timestamptz not null default now())`,
      // What they say there. A comment is open until it is settled.
      sql()`create table if not exists study_editorial (
        id uuid primary key, reader text not null, page text not null, title text not null, spot json, words text not null, version text,
        made timestamptz not null default now(), changed timestamptz not null default now(), handed timestamptz, reply text, replied timestamptz, settled timestamptz)`,
      sql()`alter table study_editorial add column if not exists replied timestamptz`,
      sql()`create index if not exists study_editorial_page on study_editorial (page)`,
    ])
    .catch((e: unknown) => {
      tables = null;
      throw e;
    }));
