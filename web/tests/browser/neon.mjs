// Stands in for Neon, for Vercel's store of files and for Claude while testing. Of Neon: its database over HTTP, on a real Postgres that runs in this
// process, and as much of its accounts as signing in with a code takes. Every code is 123456.
import { createServer } from "node:http";
import { PGlite, types } from "@electric-sql/pglite";
import { provider } from "./oauth.mjs";

const live = await PGlite.create();
/** Another database, empty, to bring a copy back into. */
const spare = await PGlite.create();
for (const d of [live, spare]) await d.exec(`create schema neon_auth; create table neon_auth."user" (id text primary key, email text unique, name text, "emailVerified" boolean, "createdAt" timestamptz)`);
const asText = Object.fromEntries(Object.values(types).filter((x) => typeof x === "number").map((oid) => [oid, (v) => v]));
const query = async (on, { query, params }) => {
  const r = await on.query(query, params, { rowMode: "array", parsers: asText });
  return { fields: r.fields.map((f) => ({ name: f.name, dataTypeID: f.dataTypeID })), rows: r.rows, command: "", rowCount: r.affectedRows ?? r.rows.length };
};

const PORT = Number(process.argv[2]);
const oauth = provider(`http://localhost:${PORT}`, `http://localhost:${PORT - 1}`);
const TOKEN = "__Secure-neon-auth.session_token";
const asked = new Set();
const sessions = new Map();
const blobs = new Map();
const now = () => new Date().toISOString();
const cookie = (value, age) => ({ "set-cookie": `${TOKEN}=${value}; Path=/; HttpOnly; Secure; SameSite=Lax; Max-Age=${age}` });
const tokenOf = (q) => q.headers.cookie?.match(/session_token=([^;]+)/)?.[1];

/** What it "reads" in handwriting: the first line is what is reviewed below, and nothing may tell it the exercise. */
const transcription = (ask, all) => {
  const rows = Number(ask.at(-1).text.match(/1 to (\d+)/)?.[1]);
  if (!rows || ask[0].type !== "image" || /@example|user-|fewer than six|below-six/.test(all)) return null;
  const line = (n, text, other = "") => ({ rows: [n], text, unsure: !!other, other });
  const said = [line(1, "In a group with 4 elements every element has order $2$"), line(2, "so $xy = yx$", "so $xy = y^x$"), line(3, "and we are done")];
  return JSON.stringify({ lines: said.slice(0, rows) });
};

/** A reply of Claude's as it is streamed: one text, in the form asked for. */
const claude = (body) => {
  const ask = body.messages[0].content;
  const all = JSON.stringify(body);
  if (Array.isArray(ask)) return streamed(body, transcription(ask, all));
  // Nothing about the reader may be sent, and the exercise must have come from the library.
  const fit = !/@example|user-/.test(all) && ask.includes("fewer than six elements") && ask.includes("What any correct answer must establish");
  if (!fit) return [400, { type: "error", error: { type: "invalid_request_error", message: "not the request that was expected" } }];
  const remarks = ask.includes("4 elements every element") ? [
    { kind: "error", quote: "every element  has order $2$", text: 'What of $\\mathbb{Z}/4$? <img src=x onerror="window.broken=1"> $\\kern-9999em x$ [a](javascript:window.broken=1)' },
    { kind: "slip", quote: "a group with 4 elements", text: "", fix: "a group with four elements" },
    { kind: "gap", quote: "words that are not in the answer", text: "This is not shown." },
  ] : [];
  return streamed(body, ask.includes("break the form") ? "{" : JSON.stringify({ remarks, judged: true }));
};
const streamed = (body, text) => {
  if (!text) return [400, { type: "error", error: { type: "invalid_request_error", message: "not the request that was expected" } }];
  const events = [
    { type: "message_start", message: { id: "m", type: "message", role: "assistant", model: body.model, content: [], stop_reason: null, stop_sequence: null, usage: { input_tokens: 10, output_tokens: 1 } } },
    { type: "content_block_start", index: 0, content_block: { type: "text", text: "", citations: null } },
    { type: "content_block_delta", index: 0, delta: { type: "text_delta", text } },
    { type: "content_block_stop", index: 0 },
    { type: "message_delta", delta: { stop_reason: "end_turn", stop_sequence: null }, usage: { output_tokens: 20 } },
    { type: "message_stop" },
  ];
  return [200, events.map((e) => `event: ${e.type}\ndata: ${JSON.stringify(e)}\n\n`).join(""), { "content-type": "text/event-stream" }];
};

const answers = {
  "/v1/messages": claude,
  "/sql": async (body, q, _url, _raw, db = q.headers["neon-connection-string"]?.includes("/spare") ? spare : live) => [200, body.queries ? { results: await db.transaction(async (t) => { const out = []; for (const q of body.queries) out.push(await query(t, q)); return out; }) } : await query(db, body)],
  "/auth/email-otp/send-verification-otp": (body) => (/^\S+@\S+$/.test(body.email) ? (asked.add(body.email), [200, { success: true }]) : [400, { code: "INVALID_EMAIL" }]),
  "/auth/sign-in/email-otp": async ({ email, otp }) => {
    if (!asked.has(email) || otp !== "123456") return [400, { code: "INVALID_OTP" }];
    const token = crypto.randomUUID();
    const user = { id: `user-${email.split("@")[0]}`, email, name: "", emailVerified: true, createdAt: now(), updatedAt: now() };
    await live.query(`insert into neon_auth."user" values ($1, $2, '', true, now()) on conflict do nothing`, [user.id, email]);
    sessions.set(token, { user, session: { id: token, token, userId: user.id, createdAt: now(), updatedAt: now(), expiresAt: new Date(Date.now() + 864e5).toISOString() } });
    oauth.signedIn(sessions.get(token));
    return [200, { token, user }, cookie(token, 86400)];
  },
  "/auth/get-session": async (_, q) => {
    const found = sessions.get(tokenOf(q));
    const known = found && (await live.query(`select 1 from neon_auth."user" where id = $1`, [found.user.id])).rows.length;
    return [200, known ? found : null];
  },
  // As Neon does when somebody has been signed in for long: "stale" may not do it this way.
  "/auth/delete-user": async (_, q) => {
    const { user } = sessions.get(tokenOf(q));
    if (user.id === "user-stale") return [400, { code: "SESSION_EXPIRED", message: "Session expired" }];
    await live.query(`delete from neon_auth."user" where id = $1`, [user.id]);
    oauth.gone(user.id);
    return [200, { success: true, message: "User deleted" }];
  },
  "/blob": (_, q, url, raw) => {
    if (q.method === "PUT") {
      const pathname = url.searchParams.get("pathname");
      if (q.headers["x-vercel-blob-access"] !== "private") return [400, { error: { code: "bad_request", message: "not private" } }];
      blobs.set(pathname, { pathname, url: pathname, downloadUrl: pathname, size: raw.length, uploadedAt: now(), raw: raw.toString("base64") });
      return [200, blobs.get(pathname)];
    }
    return [200, { hasMore: false, blobs: [...blobs.values()].filter((b) => b.pathname.startsWith(url.searchParams.get("prefix"))) }];
  },
  "/blob/delete": ({ urls }) => (urls.forEach((u) => blobs.delete(u)), [200, null]),
  // Only for the tests: a file of another night.
  "/blob/older": ({ pathname, days }) => (blobs.set(pathname, { pathname, url: pathname, downloadUrl: pathname, size: 0, uploadedAt: new Date(Date.now() - days * 864e5).toISOString() }), [200, {}]),
  "/auth/sign-out": (_, q) => (sessions.delete(tokenOf(q)), [200, { success: true }, cookie("", 0)]),
};

createServer(async (q, r) => {
  const parts = [];
  for await (const part of q) parts.push(part);
  const raw = Buffer.concat(parts);
  const url = new URL(q.url, "http://x");
  const path = url.pathname.replace(/\/$/, "") || "/";
  try {
    if (/^\/auth\/(oauth2|jwks|\.well-known)|^\/\.well-known/.test(path)) {
      const [status, body, headers] = await oauth.ask(q, url, raw, path === "/auth/oauth2/authorize" ? undefined : tokenOf(q));
      return r.writeHead(status, headers).end(body);
    }
    const [status, body, headers] = path === "/" ? [200, "ready"] : answers[path] ? await answers[path](raw.length && q.method === "POST" ? JSON.parse(raw) : {}, q, url, raw) : [404, {}];
    r.writeHead(status, { "content-type": "application/json", ...headers }).end(typeof body === "string" && path.startsWith("/v1") ? body : JSON.stringify(body));
  } catch (e) {
    console.error(path, e.message);
    r.writeHead(400, { "content-type": "application/json" }).end(JSON.stringify({ message: e.message, code: e.code }));
  }
}).listen(PORT);
