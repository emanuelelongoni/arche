// The editor's desk: `node tools/desk/desk.mjs`, then http://localhost:4600/_desk/. README.md says what it is for.
//
// It builds the site from everything that is written, serves it on this computer alone, and lays a bar over each page to
// approve it or comment on it. Nothing here runs on Vercel, and nothing that is written at the desk leaves this computer
// by itself.
import { execFile, execFileSync, spawn } from "node:child_process";
import { appendFileSync, createReadStream, existsSync, mkdirSync, readFileSync, renameSync, rmSync, statSync, watch } from "node:fs";
import http from "node:http";
import { dirname, extname, join, normalize, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { build, count, gather, ready } from "./prepare.mjs";
import { Refused, Store, comments, decide, handing, sane, standing } from "./store.mjs";

const TOOLS = dirname(fileURLToPath(import.meta.url)), REPO = join(TOOLS, "..", "..");
const own = Number(process.env.DESK_PORT ?? 4600);
// Beside the main checkout, whichever worktree the desk is started from, so that what was written outlives a worktree.
const GIT = resolve(REPO, execFileSync("git", ["-C", REPO, "rev-parse", "--git-common-dir"], { encoding: "utf8" }).trim());
const FOLDER = process.env.DESK_FOLDER ?? join(dirname(GIT), ".desk");
const SITE = process.env.DESK_SITE ?? join(FOLDER, "site"), WEB = join(SITE, "web"), LIST = join(FOLDER, "texts.json");
const NOW = own + 1, LATER = own + 2; // the site as it is today, and as it will be in nine days
mkdirSync(FOLDER, { recursive: true });
// What the editor writes is private: no branch may commit it, also one whose .gitignore does not know the desk.
const hidden = join(GIT, "info", "exclude");
mkdirSync(dirname(hidden), { recursive: true });
if (!existsSync(hidden) || !/^\/?\.desk\/$/m.test(readFileSync(hidden, "utf8"))) appendFileSync(hidden, "\n.desk/\n");
const store = new Store(join(FOLDER, "data"));


// ---- the texts ----

let list = null;
const empty = { at: null, texts: [], levels: [], atoms: null, online: null, astra: null, pulls: [] };
const load = () => { list = existsSync(LIST) ? JSON.parse(readFileSync(LIST, "utf8")) : empty; };
load();
const trim = (path) => decodeURIComponent(path).replace(/(.)\/$/, "$1");

/** What the bar needs on one page: the text there, its comments, and its neighbours among those still to be read. */
function page(path) {
  const kept = store.read(), here = trim(path);
  const text = list.texts.find((t) => t.path === here) ?? null;
  const loose = Object.entries(kept.notes).filter(([, n]) => !n.text && n.path === here).map(([name, n]) => ({ ...n, name, reply: kept.replies[name] ?? null, open: !kept.replies[name]?.settles }));
  if (!text) return { text: null, comments: loose, next: first(kept) };
  const line = list.texts.filter((t) => t.ready === text.ready), at = line.indexOf(text);
  const open = (t) => t !== text && standing(t, kept) === "open";
  const short = (t) => t && { path: t.path, title: t.title };
  return {
    text: { ...text, standing: standing(text, kept) }, comments: comments(text.id, kept),
    next: short([...line.slice(at + 1), ...line.slice(0, at)].find(open)), before: short(line.slice(0, at).findLast(open)),
    left: line.filter((t) => t === text || open(t)).length,
  };
}
const first = (kept) => { const t = list.texts.find((x) => x.ready && standing(x, kept) === "open"); return t && { path: t.path, title: t.title }; };


// ---- the site ----

const job = { step: null, detail: null, since: null, failed: null };
const servers = new Map(); // port: {child, up}
const listeners = new Set();
const tell = (what) => { for (const res of listeners) res.write(`event: ${what}\ndata: ${JSON.stringify(what === "job" ? shown() : {})}\n\n`); };
const shown = () => ({ ...job, up: !!servers.get(NOW)?.up, built: existsSync(join(WEB, ".next", "BUILD_ID")) });

const answers = (port) => new Promise((done) => http.get({ host: "127.0.0.1", port, path: "/robots.txt" }, (r) => { r.resume(); done(true); }).on("error", () => done(false)));

/** Starts the site on a port, once, and waits until it answers. */
async function start(port) {
  if (servers.has(port)) return servers.get(port).ready;
  const env = { ...process.env, NEXT_TELEMETRY_DISABLED: "1", NODE_ENV: "production" };
  if (port === LATER) env.NODE_OPTIONS = `--require ${JSON.stringify(join(TOOLS, "later.cjs"))}`;
  const child = spawn(process.execPath, [join(WEB, "node_modules/next/dist/bin/next"), "start", "-H", "127.0.0.1", "-p", String(port)], { cwd: WEB, env, stdio: ["ignore", "ignore", "inherit"] });
  const server = { child, up: false };
  servers.set(port, server);
  child.on("exit", () => { if (servers.get(port) === server) { servers.delete(port); tell("job"); } });
  server.ready = (async () => {
    for (let i = 0; i < 240 && servers.get(port) === server; i++) {
      if (await answers(port)) { server.up = true; tell("job"); return true; }
      await new Promise((r) => setTimeout(r, 250));
    }
    return false;
  })();
  return server.ready;
}

const stop = () => Promise.all([...servers].map(([port, { child }]) => new Promise((done) => {
  servers.delete(port);
  child.once("exit", done);
  child.kill();
  setTimeout(() => { child.kill("SIGKILL"); done(); }, 4000).unref();
})));

/** Fetches what is new and builds it. Reading pauses while the site is built; if that fails, the last site comes back. */
async function refresh() {
  if (job.step) return;
  const say = (step, detail = null) => {
    if (job.step === step && job.detail === detail) return;
    Object.assign(job, { step, detail });
    tell("job");
  };
  Object.assign(job, { since: new Date().toISOString(), failed: null });
  const last = join(WEB, ".next"), aside = join(FOLDER, "last-build");
  try {
    say("Starting");
    await ready();
    await gather(REPO, SITE, say);
    await stop();
    rmSync(aside, { recursive: true, force: true });
    if (existsSync(last)) renameSync(last, aside);
    // Counting works beside the building, and says nothing of its own.
    await Promise.all([build(SITE, say), count(TOOLS, SITE, `${LIST}.new`, () => {}).then(() => renameSync(`${LIST}.new`, LIST))]);
    rmSync(aside, { recursive: true, force: true });
    load();
  } catch (e) {
    console.error(e);
    job.failed = e.message;
    if (existsSync(aside)) {
      rmSync(last, { recursive: true, force: true });
      renameSync(aside, last);
    }
  }
  Object.assign(job, { step: null, detail: null });
  tell("job");
  tell("data");
  if (existsSync(join(last, "BUILD_ID"))) await start(NOW);
}


// ---- answering ----

const TYPES = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".mjs": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8", ".svg": "image/svg+xml", ".woff2": "font/woff2" };
const give = (res, status, type, body) => res.writeHead(status, { "content-type": type, "cache-control": "no-store" }).end(body);
const json = (res, value, status = 200) => give(res, status, "application/json", JSON.stringify(value));

/** The desk's own files, and those it borrows from the site: formulas and the typeface. */
function open(res, path) {
  const from = [["katex/", join(WEB, "node_modules/katex/dist")], ["type/", join(REPO, "web/public/treatise")], ["design/", join(REPO, "design")], ["", join(TOOLS, "ui")]];
  const [start, folder] = from.find(([s]) => path.startsWith(s));
  const file = normalize(join(folder, path.slice(start.length) || "desk.html"));
  if (!file.startsWith(folder + sep) || !existsSync(file) || !statSync(file).isFile()) return give(res, 404, "text/plain", "Not here.");
  res.writeHead(200, { "content-type": TYPES[extname(file)] ?? "application/octet-stream", "cache-control": "no-cache" });
  createReadStream(file).pipe(res);
}

async function body(req) {
  let all = "";
  req.setEncoding("utf8");
  for await (const piece of req) if ((all += piece).length > 4e6) throw new Refused("That is too long.");
  return JSON.parse(all || "{}");
}

const text = (id) => list.texts.find((t) => t.id === id) ?? (() => { throw new Refused("This text is not at the desk any more. Load the page again."); })();
const stamp = () => new Date().toISOString();

/** Everything that changes something. Each takes what was sent and returns what is answered. */
const deeds = {
  refresh: () => void refresh(),
  verdict: ({ ids, verdict }) => ids.map(text).forEach((t) => decide(store, t, verdict)),
  undo: ({ ids }) => ids.forEach((id) => store.drop("verdicts", id)),
  comment({ name, words, text: id = null, path, title, spot }) {
    if (typeof words !== "string" || !words.trim()) throw new Refused("There is nothing in this comment.");
    const before = store.all("notes")[name];
    const t = id && text(id);
    store.put("notes", name, before ? { ...before, words: words.trim(), handed: null } : { words: words.trim(), text: id, path, title, mark: t?.mark ?? null, spot, at: stamp() });
    // An approval with a remark is not an approval.
    if (id && store.all("verdicts")[id]?.verdict === "approve") store.drop("verdicts", id);
  },
  uncomment({ name }) { store.drop("notes", name); store.drop("replies", name); },
  answer({ id, words = "", choice = null, done = false }) {
    if (!store.all("tasks")[id]) throw new Refused("This assignment is not at the desk any more.");
    store.put("answers", id, { words, choice, done, at: stamp() });
  },
  handed({ names }) {
    const at = stamp();
    for (const kind of ["notes", "verdicts", "answers"]) {
      const kept = store.all(kind);
      for (const id of names[kind] ?? []) if (kept[id]) store.put(kind, id, { ...kept[id], handed: at });
    }
  },
  /** A file from Claude: assignments and replies, by kind and name. A null takes one away. */
  bring(sent) {
    const some = ["tasks", "replies", "board"].flatMap((kind) => Object.entries(sent[kind] ?? {}).map(([id, value]) => [kind, id, value]));
    if (!some.length) throw new Refused("There are no assignments, replies or dates in this file.");
    if (!some.every(([kind, id]) => sane(kind, id))) throw new Refused("This file holds names the desk cannot keep.");
    for (const [kind, id, value] of some) value === null ? store.drop(kind, id) : store.put(kind, id, value);
    return { brought: some.length };
  },
};

async function api(req, res, url) {
  const name = url.pathname.slice("/_desk/api/".length);
  if (req.method === "GET") {
    const kept = name === "events" ? null : store.read();
    if (name === "state") return json(res, { ...list, texts: list.texts.map((t) => ({ ...t, standing: standing(t, kept), comments: comments(t.id, kept) })), tasks: kept.tasks, answers: kept.answers, board: kept.board.board ?? {}, notes: Object.keys(kept.notes).length, hand: handing(kept, list.texts), job: shown() });
    if (name === "page") return json(res, page(url.searchParams.get("path") ?? "/"));
    if (name === "events") {
      res.writeHead(200, { "content-type": "text/event-stream", "cache-control": "no-store" });
      res.write(`event: job\ndata: ${JSON.stringify(shown())}\n\n`);
      listeners.add(res);
      return req.on("close", () => listeners.delete(res));
    }
    return json(res, { says: "There is no such thing." }, 404);
  }
  // Another site that is open in the same browser must not be able to write here.
  if (req.method !== "POST" || req.headers.origin !== `http://${req.headers.host}` || !req.headers["content-type"]?.startsWith("application/json")) return json(res, { says: "Refused." }, 403);
  if (!Object.hasOwn(deeds, name)) return json(res, { says: "There is no such thing." }, 404);
  try {
    json(res, deeds[name](await body(req)) ?? {});
    tell("data");
  } catch (e) {
    if (!(e instanceof Refused || e instanceof SyntaxError)) console.error(e);
    json(res, { says: e instanceof Refused ? e.message : "The desk could not keep this." }, e instanceof Refused ? 409 : 400);
  }
}

const BAR = '<script src="/_desk/bar.js" defer></script>';
// A story asks the browser for the day too, so on its page the browser's clock goes nine days ahead as well.
const AHEAD = `<script>window.__later=true;${readFileSync(join(TOOLS, "later.cjs"), "utf8").replace(/^\/\/.*\n/gm, "")}</script>`;

/** Hands a request on to the site, and lays the bar over each page that comes back. */
async function pass(req, res, url) {
  const later = url.pathname.startsWith("/day/"), port = later ? LATER : NOW;
  if (!servers.get(port)?.up) {
    const possible = existsSync(join(WEB, ".next", "BUILD_ID")) && !job.step;
    if (possible) await start(port);
    if (!servers.get(port)?.up) {
      if (!req.headers.accept?.includes("text/html")) return give(res, 503, "text/plain", "The site is being built.");
      return give(res, 503, TYPES[".html"], readFileSync(join(TOOLS, "ui", "wait.html")));
    }
  }
  const headers = { ...req.headers };
  if (headers.accept?.includes("text/html")) for (const h of ["accept-encoding", "if-none-match", "if-modified-since"]) delete headers[h];
  const sent = http.request({ host: "127.0.0.1", port, path: req.url, method: req.method, headers }, (back) => {
    if (!back.headers["content-type"]?.startsWith("text/html") || back.headers["content-encoding"]) {
      res.writeHead(back.statusCode, back.headers);
      return back.pipe(res);
    }
    const pieces = [];
    back.on("data", (p) => pieces.push(p)).on("end", () => {
      const html = Buffer.concat(pieces).toString().replace(/<head[^>]*>/, (head) => head + (later ? AHEAD : "") + BAR);
      const { "content-length": _, etag, "transfer-encoding": __, ...rest } = back.headers;
      res.writeHead(back.statusCode, { ...rest, "cache-control": "no-store" }).end(html);
    });
  });
  sent.on("error", () => (res.headersSent ? res.destroy() : give(res, 502, "text/plain", "The site did not answer.")));
  req.pipe(sent);
}

const hosts = new Set([`localhost:${own}`, `127.0.0.1:${own}`]);
const desk = http.createServer((req, res) => {
  // Any other name for this computer is a trick to read the desk from outside.
  if (!hosts.has(req.headers.host)) return give(res, 403, "text/plain", "The desk answers only on this computer.");
  let url;
  try {
    url = new URL(req.url, `http://${req.headers.host}`);
    decodeURIComponent(url.pathname);
  } catch {
    return give(res, 400, "text/plain", "That is not an address.");
  }
  if (url.pathname === "/_desk") return res.writeHead(302, { location: "/_desk/" }).end();
  const work = url.pathname.startsWith("/_desk/api/") ? api(req, res, url)
    : url.pathname.startsWith("/_desk/") ? open(res, decodeURIComponent(url.pathname.slice(7)))
    : url.pathname === "/sw.js" ? give(res, 404, "text/plain", "Nothing is kept for later here.") // it would show old pages
    : pass(req, res, url);
  Promise.resolve(work).catch((e) => { console.error(e); res.headersSent ? res.destroy() : give(res, 500, "text/plain", "The desk made a mistake; its window says which."); });
});

const show = () => {
  console.log(`The desk is at http://localhost:${own}/_desk/  (Ctrl C closes it)`);
  if (process.platform === "darwin" && !process.env.DESK_QUIET) execFile("open", [`http://localhost:${own}/_desk/`]);
};
desk.on("error", (e) => {
  if (e.code !== "EADDRINUSE") throw e;
  console.log("The desk is open already.");
  show();
});
desk.listen(own, "127.0.0.1", () => {
  show();
  // Claude may write assignments and replies straight into the folder.
  let soon;
  for (const kind of ["tasks", "replies", "board"]) watch(join(store.folder, kind), () => { clearTimeout(soon); soon = setTimeout(() => tell("data"), 150); });
  if (!list.at || !shown().built) refresh();
  else start(NOW);
});
const close = async () => { await stop(); process.exit(); };
process.on("SIGINT", close).on("SIGTERM", close).on("SIGHUP", close);
