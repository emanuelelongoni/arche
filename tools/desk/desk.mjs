// The editor's desk: `node tools/desk/desk.mjs`, then http://localhost:4600/_desk/. README.md says what it is for.
//
// It builds the site from everything that is written, serves it on this computer alone, and lays a bar over each page to
// approve it or comment on it. Nothing here runs on Vercel, and nothing that is written at the desk leaves this computer
// by itself.
import { execFile, execFileSync, spawn } from "node:child_process";
import { appendFileSync, cpSync, createReadStream, existsSync, mkdirSync, readFileSync, renameSync, rmSync, statSync, watch, writeFileSync } from "node:fs";
import http from "node:http";
import { dirname, extname, join, normalize, resolve, sep } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { blamed, build, count, gather, made, open as pullRequests, python, ready, run } from "./prepare.mjs";
import { dated, KINDS, numbers, register } from "./gaps.mjs";
import { again, checks, offered, waits, Refused, Store, comments, decide, handing, letGo, passes, release, sane, standing } from "./store.mjs";

const TOOLS = dirname(fileURLToPath(import.meta.url)), REPO = join(TOOLS, "..", "..");
const own = Number(process.env.DESK_PORT ?? 4600);
// Beside the main checkout, whichever worktree the desk is started from, so that what was written outlives a worktree.
const GIT = resolve(REPO, execFileSync("git", ["-C", REPO, "rev-parse", "--git-common-dir"], { encoding: "utf8" }).trim());
const FOLDER = process.env.DESK_FOLDER ?? join(dirname(GIT), ".desk");
const LIST = join(FOLDER, "texts.json"), LIVE = join(FOLDER, "live.json"), VERIFY = join(FOLDER, "verify.json"), DAYS = join(FOLDER, "verify-days.json"), BY_HAND = join(FOLDER, "by-hand"), PULLS = join(FOLDER, "pulls.json");
// Two copies of the site: one is read while the other is built. Each has two ports, for today and for nine days ahead.
const COPIES = [join(FOLDER, "site"), join(FOLDER, "site-2")];
const NOW = 0, LATER = 1;
const port = (copy, when) => own + 1 + 2 * copy + when;
/** Which copy is read, and what it was made from: {copy, sign, made, at, out}. */
let live = existsSync(LIVE) ? JSON.parse(readFileSync(LIVE, "utf8")) : { copy: 0, sign: null, made: null, at: null, out: [] };
const web = (copy = live.copy) => join(COPIES[copy], "web");
const built = (copy = live.copy) => existsSync(join(web(copy), ".next", "BUILD_ID"));
mkdirSync(FOLDER, { recursive: true });
// What the editor writes is private: no branch may commit it, also one whose .gitignore does not know the desk.
const hidden = join(GIT, "info", "exclude");
mkdirSync(dirname(hidden), { recursive: true });
if (!existsSync(hidden) || !/^\/?\.desk\/$/m.test(readFileSync(hidden, "utf8"))) appendFileSync(hidden, "\n.desk/\n");
const store = new Store(join(FOLDER, "data"));


// ---- the texts ----

let list = null;
const empty = { at: null, texts: [], beside: [], batches: [], names: {}, levels: [], atoms: null, online: null, astra: null, pulls: [] };
let online = null; // what is online and still to verify, as verify.py found it
const load = () => {
  list = existsSync(LIST) ? JSON.parse(readFileSync(LIST, "utf8")) : empty;
  try { online = JSON.parse(readFileSync(VERIFY, "utf8")); } catch { online = null; } // it is counted again after the next fetching
};
load();
const trim = (path) => decodeURIComponent(path).replace(/(.)\/$/, "$1");

/** What the bar needs on one page: the text there, its comments, and its neighbours among those still to be read. */
function page(path) {
  const kept = store.read(), here = trim(path), some = all(kept);
  const text = some.find((t) => t.path === here) ?? some.find((t) => t.kind === "inquiry" && here.startsWith(`${t.path}/`)) ?? null; // a chapter
  const still = online && register({ texts: online.texts.filter((t) => t.path === here || t.path?.startsWith("/inquiry/") && here.startsWith(`${t.path}/`)) }, kept).texts[0];
  const verify = still?.gaps.length ? still : null;
  const loose = Object.entries(kept.notes).filter(([, n]) => !n.text && n.path === here).map(([name, n]) => ({ ...n, name, reply: kept.replies[name] ?? null, open: !kept.replies[name]?.settles }));
  if (!text) return { made: live.made, verify, text: null, comments: loose, next: first(kept) };
  const order = text.beyond ? list.beyond.find((f) => f.field === text.beyond).parts.flatMap((p) => p.texts) : []; // as the section shows them
  const line = text.beyond ? order.map((id) => some.find((t) => t.id === id)).filter(Boolean) : some.filter((t) => !t.beyond && t.ready === text.ready && !t.asked === !text.asked && !t.draft === !text.draft && !t.rests === !text.rests), at = line.indexOf(text);
  const open = (t) => t !== text && standing(t, kept) === "open";
  const short = (t) => t && { path: t.path, title: t.title };
  return {
    made: live.made, verify, text: { ...text, standing: standing(text, kept), checks: checks(text) }, comments: comments(text.id, kept),
    next: short([...line.slice(at + 1), ...line.slice(0, at)].find(open)), before: short(line.slice(0, at).findLast(open)),
    left: line.filter((t) => t === text || open(t)).length,
  };
}
/** The texts as the editor meets them, with what they wrote. */
const all = (kept) => list.texts.map((t) => again(t, kept));
const first = (kept) => { const t = all(kept).find((x) => x.ready && x.asked && standing(x, kept) === "open"); return t && { path: t.path, title: t.title }; };


// ---- the site ----

const job = { step: null, detail: null, failed: null, limited: false }; // limited: GitHub answers no questions for now, only git does
const servers = new Map(); // port: {child, up, ready}
const listeners = new Set();
const tell = (what) => { for (const res of listeners) res.write(`event: ${what}\ndata: ${JSON.stringify(what === "job" ? shown() : {})}\n\n`); };
const shown = () => ({ ...job, verifying, up: !!servers.get(port(live.copy, NOW))?.up, at: live.at, out: live.out, less: live.less ?? [], unverified, auto: !existsSync(BY_HAND) });

const answers = (at) => new Promise((done) => http.get({ host: "127.0.0.1", port: at, path: "/robots.txt" }, (r) => { r.resume(); done(true); }).on("error", () => done(false)));

/** Starts a copy of the site, once, and waits until it answers. */
async function start(copy, when) {
  const at = port(copy, when);
  if (servers.has(at)) return servers.get(at).ready;
  const env = { ...process.env, NEXT_TELEMETRY_DISABLED: "1", NODE_ENV: "production" };
  if (when === LATER) env.NODE_OPTIONS = `--require ${JSON.stringify(join(TOOLS, "later.cjs"))}`;
  const child = spawn(process.execPath, [join(web(copy), "node_modules/next/dist/bin/next"), "start", "-H", "127.0.0.1", "-p", String(at)], { cwd: web(copy), env, stdio: ["ignore", "ignore", "inherit"] });
  const server = { child, up: false };
  servers.set(at, server);
  child.on("exit", () => { if (servers.get(at) === server) { servers.delete(at); tell("job"); } });
  server.ready = (async () => {
    for (let i = 0; i < 240 && servers.get(at) === server; i++) {
      if (await answers(at)) { server.up = true; tell("job"); return true; }
      await new Promise((r) => setTimeout(r, 250));
    }
    return false;
  })();
  return server.ready;
}

/** Stops the servers of a copy, or all of them. */
const stop = (copy) => Promise.all([...servers].filter(([at]) => copy === undefined || at === port(copy, NOW) || at === port(copy, LATER)).map(([at, { child }]) => new Promise((done) => {
  servers.delete(at);
  child.once("exit", done);
  child.kill();
  setTimeout(() => { child.kill("SIGKILL"); done(); }, 4000).unref();
})));

let fresher = null; // a newer desk, once one is merged
let counted = 0, tried = null; // when the last fetch or count began, and what the last fetch was made from

/** Fetches what is new and builds it in the copy that nobody reads. Only when that one answers does it take the other's place. */
async function refresh() {
  if (job.step) return;
  const say = (step, detail = null) => {
    if (job.step === step && job.detail === detail) return;
    Object.assign(job, { step, detail });
    tell("job");
  };
  counted = Date.now();
  job.failed = null;
  const copy = built() ? 1 - live.copy : live.copy, site = COPIES[copy];
  try {
    say("Looking for what is new");
    await ready(PULLS);
    let { pulls, sign, limited } = await pullRequests(REPO, PULLS);
    job.limited = limited;
    // What did not build last time will not build now, unless one of those left out was touched since, which may mend the others too.
    // A desk that has just been started tries them all: it may be a newer one that knows better whom to blame.
    let out = tried !== null && live.out.every((o) => pulls.some((p) => p.n === o.n && p.sha === o.sha)) ? live.out : [];
    pulls = pulls.filter((p) => !out.some((o) => o.n === p.n));
    tried = sign;
    await stop(copy);
    for (let round = 1; ; round++) {
      const less = await gather(REPO, site, pulls, say);
      const now = await made(site);
      if (now === live.made && built()) {
        await count(TOOLS, site, `${LIST}.new`, say);
        live = { ...live, sign, out, less, at: new Date().toISOString() };
        break;
      }
      // The model that reads each text for the search by meaning takes minutes. What it read for the other copy is taken over.
      const read = (c) => join(web(c), ".next", "cache", "meaning");
      if (existsSync(join(read(1 - copy), "points.bin"))) cpSync(read(1 - copy), read(copy), { recursive: true });
      // Counting works beside the building, and says nothing of its own. A site that did not get finished must not look so.
      rmSync(join(web(copy), ".next", "BUILD_ID"), { force: true });
      const vain = new AbortController(); // a site that does not build is put together anew, so nobody waits for its numbers
      const [counting, building] = await Promise.allSettled([count(TOOLS, site, `${LIST}.new`, () => {}, vain.signal), build(site, say).catch((e) => { vain.abort(); throw e; })]);
      const failed = [building, counting].find((r) => r.status === "rejected")?.reason;
      if (!failed) {
        say("Opening the new site");
        if (!(await start(copy, NOW))) throw new Error("The new site was built, but did not start.");
        live = { copy, sign, made: now, out, less, at: new Date().toISOString() };
        break;
      }
      // Work that is half done may not build. It waits outside, so that it does not hold up the rest.
      const guilty = building.status === "rejected" ? await blamed(REPO, pulls, failed.message) : [];
      if (!guilty.length || round === 3) throw failed;
      console.error(`Left out, because the site does not build with it: ${guilty.map((p) => p.n).join(", ")}\n${failed.message}`);
      out = [...out, ...guilty.map(({ n, sha, title }) => ({ n, sha, title }))];
      pulls = pulls.filter((p) => !guilty.includes(p));
    }
    renameSync(`${LIST}.new`, LIST);
    writeFileSync(LIVE, JSON.stringify(live));
    load();
    tell("data");
    if (live.copy === copy && built(1 - copy)) await stop(1 - copy);
    fresher = await newer();
    verify();
  } catch (e) {
    console.error(e);
    job.failed = e.message;
    if (built()) start(live.copy, NOW);
  }
  Object.assign(job, { step: null, detail: null });
  tell("job");
}

let verifying = false, unverified = null; // why the last count of what is still to verify failed

/** Looks through what is online for what is still to verify. It works beside everything else, after the texts are there. */
async function verify() {
  if (verifying) return;
  verifying = true;
  unverified = null;
  tell("job");
  try {
    await run("nice", [await python(FOLDER), join(TOOLS, "verify.py"), VERIFY], { cwd: REPO, env: { ...process.env, ARCHE_GITHUB_STALE: "1" } });
    load();
    const today = new Date().toLocaleDateString("en-CA");
    writeFileSync(DAYS, JSON.stringify(dated(days(), numbers(register(online, store.read())), today)));
  } catch (e) {
    console.error(`Could not count what is still to verify: ${e.message}`);
    unverified = String(e.stderr || e.message).trim().split("\n").at(-1).slice(0, 300);
  }
  verifying = false;
  tell("job");
  tell("data");
}
const days = () => (existsSync(DAYS) ? JSON.parse(readFileSync(DAYS, "utf8")) : []);

/** How many changes to the desk itself are merged and not in this copy, and how to get them. */
async function newer() {
  const git = (...args) => run("git", ["-C", REPO, ...args]), base = "claude/inquiry-uniform-fibres";
  const missing = Number(await git("rev-list", "--count", "--no-merges", `HEAD..origin/${base}`, "--", "tools/desk", "tools/astra.py", "tools/astra_work.py").catch(() => 0));
  const branch = await git("branch", "--show-current").catch(() => "");
  return missing ? { missing, how: branch === base ? "git pull" : `git pull origin ${base}` } : null;
}

const PAUSE = 10 * 60e3; // a build keeps the computer busy for minutes, and the threads push all the time

/** Once a minute, while the desk or a page is open: is there something new? Astra's verdicts change without a push, so they are counted again now and then. */
async function look() {
  if (!listeners.size || job.step || existsSync(BY_HAND) || Date.now() - counted < PAUSE) return;
  try {
    const { sign, limited } = await pullRequests(REPO, PULLS);
    job.limited = limited;
    if (job.step) return;
    if (sign !== live.sign && sign !== tried) return await refresh();
    counted = Date.now();
    await count(TOOLS, COPIES[live.copy], `${LIST}.new`, () => {});
    if (job.step) return;
    renameSync(`${LIST}.new`, LIST);
    load();
    tell("data");
    if (Date.now() - Date.parse(online?.at ?? 0) > 60 * 60e3) verify();
  } catch (e) {
    console.error(`Could not look for what is new: ${e.message}`); // no network, most likely; the next minute tries again
  }
}


// ---- answering ----

const TYPES = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".mjs": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8", ".svg": "image/svg+xml", ".woff2": "font/woff2", ".woff": "font/woff", ".ttf": "font/ttf", ".json": "application/json", ".wasm": "application/wasm", ".png": "image/png", ".map": "application/json" };
const give = (res, status, type, body) => res.writeHead(status, { "content-type": type, "cache-control": "no-store" }).end(body);
/** How many texts online lack something, and in how many a fault is known. */
const lacks = (texts) => ({ left: texts.filter((t) => t.state !== "clear").length, known: texts.filter((t) => t.state === "known").length });
const json = (res, value, status = 200) => give(res, status, "application/json", JSON.stringify(value));

/** The desk's own files, and those it borrows from the site: formulas and the typeface. */
function open(res, path) {
  const from = [["katex/", join(web(), "node_modules/katex/dist")], ["type/", join(REPO, "web/public/treatise")], ["design/", join(REPO, "design")], ["", join(TOOLS, "ui")]];
  const [start, folder] = from.find(([s]) => path.startsWith(s));
  const file = normalize(join(folder, path.slice(start.length) || "desk.html"));
  if (!file.startsWith(folder + sep) || !existsSync(file) || !statSync(file).isFile()) return give(res, 404, "text/plain", "Not here.");
  res.writeHead(200, { "content-type": TYPES[extname(file)] ?? "application/octet-stream", "cache-control": "no-cache" });
  createReadStream(file).pipe(res);
}

const PROPOSALS = "docs/proposals/";
const PLAIN = new Set([".txt", ".yaml", ".py", ".ts", ".tsx", ".lean"]); // shown as they are, wherever a proposal links to them

/**
 * A page that is not on the site: a proposal, a trial, a map (beyond.yaml). It comes from the gathered copy, so its
 * scripts and links work as they stand. A build.py is run, and what it writes is shown, if the desk lists it.
 */
async function sheet(res, path) {
  const root = COPIES[live.copy];
  let file = normalize(join(root, path));
  const reading = /^library\/developments\/([\w.-]+)\.md$/.exec(path);
  if (reading) return res.writeHead(302, { location: `/read/${reading[1]}` }).end();
  const beside = PLAIN.has(extname(file)) && ["docs", "lean", "library", "web"].some((f) => file.startsWith(join(root, f) + sep));
  if (!(file.startsWith(join(root, PROPOSALS)) || beside) || !existsSync(file)) return give(res, 404, "text/plain", "Not here.");
  const known = (f) => list.texts.some((t) => t.file && join(root, t.file) === f);
  if (statSync(file).isDirectory()) {
    const to = ["index.html", "build.py", "README.md"].find((n) => existsSync(join(file, n)) && (n !== "build.py" || known(join(file, n))));
    return to ? res.writeHead(302, { location: `/_desk/page/${path.replace(/\/$/, "")}/${to}` }).end() : give(res, 404, "text/plain", "Not here.");
  }
  const page = (html) => give(res, 200, TYPES[".html"], html.replace(/<head[^>]*>/, (head) => head + bar()));
  const kind = extname(file);
  if (kind === ".md") return page(await written(file));
  if (kind === ".py" && known(file)) {
    const made = join(FOLDER, `sheet-${path.split("/").at(-2)}.html`);
    await run(await python(FOLDER), [file, made], { cwd: dirname(file) });
    return page(readFileSync(made, "utf8"));
  }
  if (kind === ".html") return page(readFileSync(file, "utf8"));
  give(res, 200, PLAIN.has(kind) ? "text/plain; charset=utf-8" : TYPES[kind] ?? "application/octet-stream", readFileSync(file));
}

/** A Markdown file as a page. Headings get the names that GitHub gives them, since links use those. */
async function written(file) {
  const { Marked } = await import(pathToFileURL(join(web(), "node_modules/marked/lib/marked.esm.js")).href);
  const words = (html) => html.replace(/<[^>]*>/g, "").replace(/&\w+;|&#\d+;/g, "");
  const marked = new Marked({ renderer: {
    heading({ tokens, depth }) { const inner = this.parser.parseInline(tokens); return `<h${depth} id="${words(inner).toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, "").trim().replace(/\s/g, "-")}">${inner}</h${depth}>\n`; },
  } });
  const text = readFileSync(file, "utf8").replace(/^<!--.*?-->\s*/s, ""), title = /^# (.+)$/m.exec(text)?.[1] ?? "A page";
  // A wide table scrolls by itself, not the page.
  const html = marked.parse(text).replaceAll("<table>", '<div class="wide"><table>').replaceAll("</table>", "</table></div>");
  return `<!doctype html><html lang="en-GB"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><title>${words(title).replace(/[<>&]/g, "")}</title><link rel="stylesheet" href="/_desk/design/tokens.css"><link rel="stylesheet" href="/_desk/desk.css"></head><body><main class="sheet">${html}</main></body></html>`;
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
  auto({ on }) { on ? rmSync(BY_HAND, { force: true }) : writeFileSync(BY_HAND, ""); tell("job"); if (on) look(); },
  /** `texts` holds the id and the mark of each text as it was read. The desk may have fetched a newer one meanwhile. */
  verdict({ texts, verdict, sure = false, how }) {
    const now = texts.map(({ id, mark }) => ({ ...text(id), read: mark }));
    if (now.some((t) => t.read !== t.mark)) throw new Refused("This text has changed while you read it. Load the page again.");
    now.forEach((t) => decide(store, t, verdict, { sure, how }));
  },
  /** The editor's yes to a release. `texts` is the list that was on the screen. */
  release({ texts, groups: chosen = [] }) { letGo(store, texts, all(store.read()), list.beside, { groups: list.groups, chosen, made: list.made }); },
  hold() { for (const [id, r] of Object.entries(store.all("releases"))) if (!r.handed) store.drop("releases", id); },
  undo: ({ ids }) => ids.forEach((id) => store.drop("verdicts", id)),
  comment({ name, words, text: id = null, mark = null, path, title, spot }) {
    if (typeof words !== "string" || !words.trim()) throw new Refused("There is nothing in this comment.");
    const before = store.all("notes")[name];
    store.put("notes", name, before ? { ...before, words: words.trim(), handed: null } : { words: words.trim(), text: id, path, title, mark, spot, at: stamp() });
    // An approval with a remark is not an approval.
    if (id && store.all("verdicts")[id]?.verdict === "approve") store.drop("verdicts", id);
  },
  uncomment({ name }) { store.drop("notes", name); store.drop("replies", name); },
  /** What is still to verify: these texts first, or this matter is settled. `wish: null` takes it back. */
  wish({ items, wish, words = "" }) {
    if (![null, "first", "settled"].includes(wish)) throw new Refused("There is no such wish.");
    for (const { id, title } of items) wish === null && !store.all("wishes")[id]?.handed ? store.drop("wishes", id) : store.put("wishes", id, { wish: wish ?? "dropped", title: String(title), words: String(words).trim(), at: stamp() });
  },
  answer({ id, words = "", choice = null, done = false }) {
    if (!store.all("tasks")[id]) throw new Refused("This assignment is not at the desk any more.");
    store.put("answers", id, { words, choice, done, at: stamp() });
  },
  handed({ names }) {
    const at = stamp();
    for (const kind of ["notes", "verdicts", "answers", "releases", "wishes"]) {
      const kept = store.all(kind);
      for (const id of names[kind] ?? []) if (kept[id]) store.put(kind, id, { ...kept[id], handed: at });
    }
  },
  /** A file from Claude: assignments, replies, and matters still to verify, by kind and name. A null takes one away. */
  bring(sent) {
    const some = ["tasks", "replies", "board", "matters"].flatMap((kind) => Object.entries(sent[kind] ?? {}).map(([id, value]) => [kind, id, value]));
    if (!some.length) throw new Refused("There are no assignments, replies, dates or matters in this file.");
    if (!some.every(([kind, id]) => sane(kind, id))) throw new Refused("This file holds names the desk cannot keep.");
    // A matter that says something new is open again, also where one of that name was settled.
    for (const [kind, id, value] of some) if (kind === "matters" && value?.say !== store.all(kind)[id]?.say) store.drop("wishes", `matter.${id}`);
    for (const [kind, id, value] of some) value === null ? store.drop(kind, id) : store.put(kind, id, value);
    return { brought: some.length };
  },
};

/** Everything that was ever published, from docs/releases/log.jsonl of the gathered site. */
function published() {
  const file = join(COPIES[live.copy], "docs", "releases", "log.jsonl");
  return existsSync(file) ? readFileSync(file, "utf8").trim().split("\n").map((line) => JSON.parse(line)) : [];
}
const HOMES = { reading: "library/developments/*.md", page: "library/pages/*.md", treatise: "library/treatises/*.md", subject: "library/subjects/*.md", arc: "library/arcs/*.md", atlas: "library/atlas/*.md", guide: "library/guides/*.md", story: "web/components/days/stories/*.tsx", drills: "library/drills/*.yaml", family: "library/drills/families/*.yaml", design: "docs/proposals/levels/designs/*.yaml", inquiry: "library/inquiries/*/text.md" };
/** What a release changed in a text, as git has it. The names come from the log, never from the address alone. */
async function changed(text, sha) {
  const log = published(), at = log.filter((e) => e.at).map((e) => e.release), before = at[at.indexOf(sha) - 1];
  if (!before || !log.some((e) => e.text === text && e.release === sha)) return { diff: null };
  const [kind, name] = text.split(":");
  return { diff: await run("git", ["-C", REPO, "diff", "-U1", "--word-diff=plain", before, sha, "--", HOMES[kind].replace("*", name)]).catch(() => null) };
}

async function api(req, res, url) {
  const name = url.pathname.slice("/_desk/api/".length);
  if (req.method === "GET") {
    const kept = name === "events" ? null : store.read();
    if (name === "groups") return json(res, list.groups?.find((g) => g.id === url.searchParams.get("id"))?.entries ?? []);
    if (name === "state") {
      const next = release(kept, all(kept), list.beside), groups = offered(kept, list.groups).map(({ entries, ...g }) => g);
      // The heavy parts are asked for when they are shown: what changed in each text, the plan, and the names of everything.
      const { levels, names, beside, made, ...light } = list;
      return json(res, { ...light, planned: levels.length > 0, register: online && { at: online.at, texts: online.texts.length, ...lacks(register(online, kept).texts) }, texts: all(kept).map(({ changes, needs, ...t }, _, some) => ({ ...t, ...(changes && { changed: changes.length }), checks: checks(t), standing: standing(t, kept), passes: passes({ ...t, needs }, kept, some), comments: comments(t.id, kept) })), release: next, groups, waits: waits(next, groups), releases: kept.releases, tasks: kept.tasks, answers: kept.answers, board: kept.board.board ?? {}, notes: Object.keys(kept.notes).length, hand: handing(kept, list.texts), fresher, job: shown() });
    }
    if (name === "changes") return json(res, Object.fromEntries((url.searchParams.get("of") ?? "").split(",").map((id) => [id, list.texts.find((t) => t.id === id)?.changes ?? []])));
    if (name === "levels") return json(res, list.levels);
    if (name === "names") return json(res, list.names);
    if (name === "verify") {
      if (!online) return json(res, null);
      const part = url.searchParams.get("part");
      if (part) return json(res, ["entries", "sentences", "narrow"].includes(part) ? online[part] : []);
      const { entries, sentences, narrow, ...found } = register(online, kept);
      return json(res, { ...found, kinds: Object.fromEntries(Object.entries(KINDS).map(([k, [title, says]]) => [k, { title, says }])), entries: entries.length, sentences: sentences.length, narrow: narrow.length, days: days() });
    }
    if (name === "page") return json(res, page(url.searchParams.get("path") ?? "/"));
    if (name === "log") return json(res, published());
    if (name === "changed") return json(res, await changed(url.searchParams.get("text") ?? "", url.searchParams.get("release") ?? ""));
    if (name === "events") {
      res.writeHead(200, { "content-type": "text/event-stream", "cache-control": "no-store" });
      res.write(`event: job\ndata: ${JSON.stringify(shown())}\n\n`);
      listeners.add(res);
      look();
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

const bar = () => `<script src="/_desk/bar.js" data-made="${live.made ?? ""}" defer></script>`;
// A story asks the browser for the day too, so on its page the browser's clock goes nine days ahead as well.
const AHEAD = `<script>window.__later=true;${readFileSync(join(TOOLS, "later.cjs"), "utf8").replace(/^\/\/.*\n/gm, "")}</script>`;

/** A page that was opened before the last fetch asks for files that only the other copy has. Their names never mean two things. */
function kept(res, path) {
  for (const copy of [live.copy, 1 - live.copy]) {
    const folder = join(web(copy), ".next", "static"), file = normalize(join(folder, path));
    if (!file.startsWith(folder + sep) || !existsSync(file) || !statSync(file).isFile()) continue;
    res.writeHead(200, { "content-type": TYPES[extname(file)] ?? "application/octet-stream", "cache-control": "public, max-age=31536000, immutable" });
    return createReadStream(file).pipe(res);
  }
  give(res, 404, "text/plain", "Not here.");
}

/** Hands a request on to the site, and lays the bar over each page that comes back. */
async function pass(req, res, url) {
  if (url.pathname.startsWith("/_next/static/")) return kept(res, decodeURIComponent(url.pathname.slice(14)));
  const later = url.pathname.startsWith("/day/"), at = port(live.copy, later ? LATER : NOW);
  if (!servers.get(at)?.up && !(built() && (await start(live.copy, later ? LATER : NOW)))) {
    if (!req.headers.accept?.includes("text/html")) return give(res, 503, "text/plain", "The site is being built.");
    return give(res, 503, TYPES[".html"], readFileSync(join(TOOLS, "ui", "wait.html")));
  }
  const headers = { ...req.headers };
  if (headers.accept?.includes("text/html")) for (const h of ["accept-encoding", "if-none-match", "if-modified-since"]) delete headers[h];
  const sent = http.request({ host: "127.0.0.1", port: at, path: req.url, method: req.method, headers }, (back) => {
    if (!back.headers["content-type"]?.startsWith("text/html") || back.headers["content-encoding"]) {
      res.writeHead(back.statusCode, back.headers);
      return back.pipe(res);
    }
    const pieces = [];
    back.on("data", (p) => pieces.push(p)).on("end", () => {
      const html = Buffer.concat(pieces).toString().replace(/<head[^>]*>/, (head) => head + (later ? AHEAD : "") + bar());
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
    : url.pathname.startsWith("/_desk/page/") ? sheet(res, decodeURIComponent(url.pathname.slice(12)))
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
  for (const kind of ["tasks", "replies", "board", "matters"]) watch(join(store.folder, kind), () => { clearTimeout(soon); soon = setTimeout(() => tell("data"), 150); });
  if (!list.at || !built()) refresh();
  else {
    start(live.copy, NOW);
    if (!online) verify();
  }
  newer().then((f) => { fresher = f; });
  setInterval(look, 60e3);
});
const close = async () => { await stop(); process.exit(); };
process.on("SIGINT", close).on("SIGTERM", close).on("SIGHUP", close);
