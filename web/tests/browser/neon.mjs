// Stands in for Neon while testing: its database over HTTP, on a real Postgres that runs in this
// process, and as much of its accounts as signing in with a code takes. Every code is 123456.
import { createServer } from "node:http";
import { PGlite, types } from "@electric-sql/pglite";

const db = await PGlite.create();
const asText = Object.fromEntries(Object.values(types).filter((x) => typeof x === "number").map((oid) => [oid, (v) => v]));
const query = async (on, { query, params }) => {
  const r = await on.query(query, params, { rowMode: "array", parsers: asText });
  return { fields: r.fields.map((f) => ({ name: f.name, dataTypeID: f.dataTypeID })), rows: r.rows, command: "", rowCount: r.affectedRows ?? r.rows.length };
};

const TOKEN = "__Secure-neon-auth.session_token";
const asked = new Set();
const sessions = new Map();
const now = () => new Date().toISOString();
const cookie = (value, age) => ({ "set-cookie": `${TOKEN}=${value}; Path=/; HttpOnly; Secure; SameSite=Lax; Max-Age=${age}` });
const tokenOf = (q) => q.headers.cookie?.match(/session_token=([^;]+)/)?.[1];

const answers = {
  "/sql": async (body) => [200, body.queries ? { results: await db.transaction(async (t) => { const out = []; for (const q of body.queries) out.push(await query(t, q)); return out; }) } : await query(db, body)],
  "/auth/email-otp/send-verification-otp": (body) => (/^\S+@\S+$/.test(body.email) ? (asked.add(body.email), [200, { success: true }]) : [400, { code: "INVALID_EMAIL" }]),
  "/auth/sign-in/email-otp": ({ email, otp }) => {
    if (!asked.has(email) || otp !== "123456") return [400, { code: "INVALID_OTP" }];
    const token = crypto.randomUUID();
    const user = { id: `user-${email.split("@")[0]}`, email, name: "", emailVerified: true, createdAt: now(), updatedAt: now() };
    sessions.set(token, { user, session: { id: token, token, userId: user.id, createdAt: now(), updatedAt: now(), expiresAt: new Date(Date.now() + 864e5).toISOString() } });
    return [200, { token, user }, cookie(token, 86400)];
  },
  "/auth/get-session": (_, q) => [200, sessions.get(tokenOf(q)) ?? null],
  "/auth/sign-out": (_, q) => (sessions.delete(tokenOf(q)), [200, { success: true }, cookie("", 0)]),
};

createServer(async (q, r) => {
  let text = "";
  for await (const part of q) text += part;
  const path = new URL(q.url, "http://x").pathname;
  try {
    const [status, body, headers] = path === "/" ? [200, "ready"] : answers[path] ? await answers[path](text ? JSON.parse(text) : {}, q) : [404, {}];
    r.writeHead(status, { "content-type": "application/json", ...headers }).end(JSON.stringify(body));
  } catch (e) {
    console.error(path, e.message);
    r.writeHead(400, { "content-type": "application/json" }).end(JSON.stringify({ message: e.message, code: e.code }));
  }
}).listen(Number(process.argv[2]));
