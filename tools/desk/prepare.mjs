// Everything that is written, in one throwaway checkout, with the site built there: the base branch, main and every open
// pull request, drafts too, but not Astra's certificates, which come as pull requests of their own. The folder is for looking only. Conflicts are settled roughly, and nothing in it is
// ever pushed.
import { execFile, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";
import { shared } from "./imports.mjs";

const exec = promisify(execFile);
export const run = async (command, args, options = {}) => (await exec(command, args, { maxBuffer: 1 << 28, ...options })).stdout.trim();
const BASE = "claude/inquiry-uniform-fibres";

/** Runs a long command and hands on its last line now and then; its whole output goes into the error if it fails. */
export function long(command, args, options, tell = () => {}) {
  return new Promise((done, fail) => {
    const child = spawn(command, args, { ...options, stdio: ["ignore", "pipe", "pipe"] });
    let all = "";
    for (const stream of [child.stdout, child.stderr]) stream.on("data", (piece) => {
      all = (all + piece).slice(-20000);
      const line = all.trim().split("\n").at(-1).replace(/\x1b\[[0-9;]*m/g, "").trim();
      if (line && !line.startsWith(">")) tell(line.slice(0, 120));
    });
    child.on("error", fail);
    child.on("close", (code) => (code ? fail(new Error(`${command} ${args.slice(0, 3).join(" ")} failed:\n${all.slice(-3000)}`)) : done(all)));
  });
}

/** `order.yaml` keeps one line for each link of a reading; two branches that add the same link leave it there twice. */
export function onceEach(text) {
  let seen = new Set();
  return text.split("\n").filter((line) => {
    if (/^\S/.test(line)) seen = new Set();
    const key = line.match(/^  [^ -][^:]*(?=: )/)?.[0];
    return !key || (!seen.has(key) && seen.add(key));
  }).join("\n");
}

/** The head of a text says each thing once; two branches that add the same line at different places leave it there twice. */
export function oneHead(text) {
  if (!text.startsWith("---\n")) return text;
  const end = text.indexOf("\n---", 4), seen = new Set();
  let keep = true;
  return text.slice(0, end).split("\n").filter((line) => {
    const key = line.match(/^([\w-]+):/)?.[1];
    if (key) keep = !seen.has(key) && !!seen.add(key);
    return keep;
  }).join("\n") + text.slice(end);
}

/**
 * `objects.tsx` lists the things that compute, and every thread adds its own at the same place. Of two versions that
 * git could not join, `other` gives the entries and imports that `text` has lost.
 */
export function joined(text, other) {
  const entries = (t) => new Map([...t.matchAll(/^  "?([\w-]+)"?: \{\n[\s\S]*?^  \},\n/gm)].map((m) => [m[1], m[0]]));
  const lost = [...entries(other)].filter(([name]) => !entries(text).has(name)).map(([, entry]) => entry);
  const imports = [...other.matchAll(/^import .*from .*;\n/gm)].map((m) => m[0]).filter((line) => !text.includes(line) && lost.some((entry) => line.match(/\w+/g).some((word) => /^[A-Z]/.test(word) && new RegExp(`\\b${word}\\b`).test(entry))));
  return text.replace(/^import /m, `${imports.join("")}import `).replace(/^\};$/m, `${lost.join("").replaceAll("$", "$$$$")}};`);
}

/** Why GitHub did not answer. When the hourly limit is reached, `gh auth status` wrongly calls the sign-in invalid. */
export const barred = (said) => (/secondary rate limit/i.test(said) ? "GitHub asks for a short pause: too many questions came at once from your account. The desk tries again by itself; you need not sign in."
  : /rate limit/i.test(said) ? "GitHub answers no more requests from your account for now: its hourly limit is reached. The desk tries again by itself; you need not sign in."
  : /HTTP 401|Bad credentials|gh auth login|not logged/i.test(said) ? "GitHub does not let you in. Run: gh auth login" : `GitHub does not answer. ${said.trim().split("\n")[0].slice(0, 200)}`);

const limited = (e) => /rate limit/i.test(String(e.stderr ?? "") + e.message);

/** What the desk cannot do without, said before anything begins. While GitHub's hourly limit is reached, the pull requests that it named last (`last`) will do. */
export async function ready(last) {
  if (Number(process.versions.node.split(".")[0]) < 22) throw new Error(`The desk needs Node 22 or later; this is ${process.version}. On a Mac: brew install node`);
  await run("git", ["--version"]).catch(() => { throw new Error("The desk needs git. On a Mac: xcode-select --install"); });
  await run("gh", ["--version"]).catch(() => { throw new Error("The desk needs GitHub's command line. On a Mac: brew install gh, then gh auth login"); });
  await run("gh", ["api", "repos/{owner}/{repo}", "--jq", ".id"], { cwd: import.meta.dirname }).catch((e) => { if (!(limited(e) && existsSync(last))) throw new Error(barred(String(e.stderr ?? "") + e.message)); });
}

/**
 * The open pull requests as git alone shows them, when GitHub answers no questions: those of the last list whose branch is
 * still there, as it is now, and the newer ones. One that was closed without a merge stays until GitHub answers again.
 */
export function fromGit(last, refs) {
  const at = new Map(refs.split("\n").filter(Boolean).map((l) => l.split("\t").reverse()));
  const branches = new Map([...at].filter(([ref]) => ref.startsWith("refs/heads/")).map(([ref, sha]) => [sha, ref.slice(11)]));
  const known = last.pulls.filter((p) => !forReading(p.base)).flatMap((p) => { const sha = at.get(`refs/heads/${p.branch}`); return sha ? [{ ...p, sha }] : []; });
  const newer = [...at].flatMap(([ref, sha]) => {
    const n = Number(ref.match(/^refs\/pull\/(\d+)\/head$/)?.[1]), branch = branches.get(sha);
    return n > last.newest && branch && !forReading(branch) && ![BASE, "main", "online"].includes(branch) && !branch.startsWith("codex/") && !known.some((p) => p.branch === branch) ? [{ n, branch, base: BASE, sha, draft: false, title: `Pull request ${n}` }] : [];
  });
  return [...known, ...newer.sort((a, b) => a.n - b.n)];
}

/** The open pull requests that are gathered, and a sign that changes when one of them, or a branch they build on, does. `last` is the file that keeps GitHub's last list. */
export async function open(repo, last) {
  try {
    return { ...(await listed(repo, last)), limited: false };
  } catch (e) {
    if (!limited(e) || !existsSync(last)) throw e;
    const refs = await run("git", ["-C", repo, "ls-remote", "origin", "refs/heads/*", "refs/pull/*/head"]);
    const pulls = fromGit(JSON.parse(readFileSync(last, "utf8")), refs);
    return { pulls, sign: signed(refs.split("\n").filter((l) => [BASE, "main", "online"].some((b) => l.endsWith(`\trefs/heads/${b}`))), pulls), limited: true };
  }
}

/**
 * A pull request for a reviewer only: it shows one text that is in the working branch already, and is closed when the text
 * is settled. Corrections come through another one. To merge it here would lay an old state over a newer one.
 */
export const forReading = (branch) => branch.startsWith("claude/review-"); // its base, and its own name if git alone is asked

const signed = (heads, pulls) => createHash("sha256").update(JSON.stringify([heads.sort(), pulls.map((p) => [p.n, p.sha, p.draft])])).digest("hex");

async function listed(repo, last) {
  const all = [];
  for (let page = 1; all.length === 100 * (page - 1); page++) all.push(...JSON.parse(await run("gh", ["api", `repos/{owner}/{repo}/pulls?state=open&per_page=100&page=${page}`], { cwd: repo })));
  const pulls = all.filter((p) => !p.head.ref.startsWith("codex/") && !forReading(p.base.ref) && p.head.repo?.full_name === p.base.repo.full_name)
    .map((p) => ({ n: p.number, branch: p.head.ref, base: p.base.ref, sha: p.head.sha, draft: p.draft, title: p.title }))
    // Where two touch the same lines the later one counts, so drafts come first and the newest work last.
    .sort((a, b) => b.draft - a.draft || a.n - b.n);
  const heads = await run("git", ["-C", repo, "ls-remote", "origin", ...[BASE, "main", "online"].map((b) => `refs/heads/${b}`), "refs/pull/*/head"]);
  const own = heads.split("\n").filter((l) => l.includes("\trefs/heads/")), newest = Math.max(0, ...[...heads.matchAll(/\trefs\/pull\/(\d+)\/head$/gm)].map((m) => Number(m[1])));
  if (last) writeFileSync(last, JSON.stringify({ newest, pulls }));
  return { pulls, sign: signed(own, pulls) };
}

/** Of these pull requests, those that hold a file which this error names. The type checker names files from inside `web`. */
export async function blamed(repo, pulls, error) {
  // Files that only lead to the error say nothing. The message may begin in the middle of a list of them.
  error = error.replace(/^.*\[(Client Component \w+|Server Component)\]$/gm, "").split(/^(Import traces?:| +at .*node_modules)/m)[0];
  error = error.replace(/^> .*\n?/gm, ""); // npm repeats the command, which names files too
  // What fell comes before the calls that led there, and nearly everybody changes a file somewhere below.
  const top = error.replace(/^ +at .*\n?/gm, "");
  if (top.trim() && top !== error) { const first = await blamed(repo, pulls, top); if (first.length) return first; }
  const found = [];
  for (const p of pulls) {
    // A pull request on top of another answers only for what it adds itself.
    const own = (base) => run("git", ["-C", repo, "diff", "--name-only", `origin/${base}...origin/${p.branch}`]);
    const files = (await own(p.base).catch(() => own(BASE))).split("\n").filter(Boolean); // one that changes nothing yet is not to blame
    if (files.some((f) => { const name = f.split("/").at(-1).replace(/\.\w+$/, ""); return error.includes(f.replace(/^web\//, "")) || (name.length > 9 && name.includes(".") && error.includes(name)); })) found.push(p);
  }
  return found;
}

/** What the site and the counts are made from. When it is the same as before, nothing has to be built. */
export const made = async (site) => createHash("sha256").update((await run("git", ["-C", site, "ls-tree", "HEAD"])).split("\n").filter((l) => !/\t(tools|tests|jobs|\..*|[A-Z]+\.md)$/.test(l)).join("\n")).digest("hex");

/** The site hand-off needs the same import resolution as the preview. */
export function mergeOptions(attributes, preview = false) {
  // Of two lines that fit one file, git takes the later one.
  writeFileSync(attributes, (preview ? ["ts", "tsx", "js", "mjs"].map((e) => `web/**/*.${e} merge=imports\n`).join("") : "") + "web/lib/views/data.ts merge=views\n" + (preview ? "*.css merge=rules\nweb/scripts/check-pages.mjs merge=union\nweb/scenes/index.js merge=union\n" : ""));
  const quoted = (path) => `'${path.replaceAll("'", "'\\''")}'`;
  const driver = (name) => `${quoted(process.execPath)} ${quoted(join(import.meta.dirname, name))} %O %A %B`;
  return ["-c", `core.attributesFile=${attributes}`, "-c", `merge.rules.driver=${driver("rules.mjs")}`, "-c", `merge.imports.driver=${driver("imports.mjs")} %P`, "-c", `merge.views.driver=${driver("views.mjs")}`];
}

const LIST = "web/components/study/objects.tsx";
const remembered = (file) => { try { return JSON.parse(readFileSync(file, "utf8")); } catch { return {}; } }; // none yet, or written halfway

/** Can this git merge without a checkout, and take their side? git 2.43 is the first that can. */
const inObjects = (repo) => run("git", ["-C", repo, "merge-tree", "--write-tree", "-X", "theirs", "HEAD", "HEAD"]).then(() => true, () => false);

/** What the driver for modules has to know (imports.mjs): the working branch, where this branch left it, and where to note what gave way. */
const fitting = async (git, first, theirs, gone) => ({ DESK_FIRST: first, DESK_FORK: await git(["merge-base", first, theirs]).catch(() => ""), DESK_LOST: gone });

/** Which side counts of the files that git could not join, from its rows `mode blob stage<tab>path`, and every shared file where the branch gave way. */
function leftOver(rows, gone) {
  const files = new Map(), stages = new Map(), less = new Set(readFileSync(gone, "utf8").split("\n").filter(Boolean));
  for (const row of rows) { const [, mode, blob, stage, path] = row.match(/^(\d+) (\w+) (\d)\t([^]*)$/); stages.set(path, { ...stages.get(path), [stage]: [mode, blob, path] }); }
  for (const [path, at] of stages) {
    const stays = shared(path) && at[1] && !(at[2] && at[3]);
    if (stays) less.add(path);
    files.set(path, at[stays ? 2 : 3] ?? [null, null, path]);
  }
  return { files, less };
}

/**
 * Merges the branches among git's objects, without touching a file, and returns the last commit. With three hundred
 * branches that takes seconds where a checkout takes minutes. Style sheets, lists of checks and the list of scenes grow
 * by whole entries: `options` keeps both sides. `known` is a file that remembers each merge of the last time, so that
 * only what comes after the first new branch is merged again. `lost(branch, files)` hears where lines of a branch in the
 * site's shared code gave way to the working branch.
 */
export async function together(repo, first, branches, options, { known = null, tell = () => {}, lost = () => {} } = {}) {
  const git = (args, more) => run("git", ["-C", repo, ...args], more);
  const who = { GIT_AUTHOR_NAME: "The editor's desk", GIT_AUTHOR_EMAIL: "desk@localhost", GIT_COMMITTER_NAME: "The editor's desk", GIT_COMMITTER_EMAIL: "desk@localhost" };
  const folder = mkdtempSync(join(tmpdir(), "desk-merge-")), gone = join(folder, "lost");
  // Another way of joining gives another result, so it begins anew.
  const rules = createHash("sha256").update(options.filter((o) => !o.startsWith("core.attributesFile=")).join("\n"));
  for (const o of options) if (o.startsWith("core.attributesFile=")) rules.update(readFileSync(o.slice(20)));
  for (const name of ["prepare.mjs", "imports.mjs", "rules.mjs", "views.mjs"]) rules.update(readFileSync(join(import.meta.dirname, name)));
  const way = rules.digest("hex");
  /** The tree with some files exchanged: `[mode, blob, path]`, and no blob for a file that goes. */
  const exchange = async (tree, files) => {
    const env = { ...process.env, GIT_INDEX_FILE: join(folder, "index") };
    await git(["read-tree", tree], { env });
    for (const [mode, blob, path] of files) await git(["update-index", ...(blob ? ["--add", "--cacheinfo", `${mode},${blob},${path}`] : ["--force-remove", "--", path])], { env });
    return git(["write-tree"], { env });
  };
  try {
    let [head, ...heads] = (await git(["rev-parse", ...[first, ...branches].map((b) => `${b}^{commit}`)])).split("\n");
    const fresh = new Set((await git(["rev-list", ...heads, "--not", head])).split("\n")), kept = remembered(known), before = kept.way === way ? kept.merges : {}, now = {}, start = head;
    let done = 0;
    for (; done < heads.length; done++) {
      const step = `${head} ${heads[done]}`;
      if (fresh.has(heads[done])) { if (!before[step]) break; now[step] = before[step]; head = now[step].commit; }
    }
    // Nothing points to these commits, so git may have thrown them away by now.
    if (!(await git(["cat-file", "-e", `${head}^{commit}`]).then(() => true, () => false))) { head = start; done = 0; }
    for (const [step, m] of Object.entries(now).slice(0, done ? undefined : 0)) if (m.lost.length) lost(branches[heads.indexOf(step.split(" ")[1])], m.lost);
    for (const [i, theirs] of heads.entries()) {
      if (i < done || !fresh.has(theirs)) continue; // merged last time, or in the first commit already
      const step = `${head} ${theirs}`;
      tell(i + 1);
      writeFileSync(gone, "");
      const merged = await exec("git", ["-C", repo, ...options, "merge-tree", "--write-tree", "-z", "--no-messages", "-X", "theirs", head, theirs], { maxBuffer: 1 << 28, env: { ...process.env, ...(await fitting(git, start, theirs, gone)) } }).catch((e) => { if (e.code !== 1) throw e; return e; });
      const [found, ...left] = merged.stdout.split("\0").filter(Boolean);
      let tree = found;
      // What is left is a file deleted on one side or added on both. The newer side counts, but of what the site shares, the one that is there.
      const { files, less } = leftOver(left, gone);
      if (files.size) tree = await exchange(tree, [...files.values()]);
      const blob = (of) => git(["rev-parse", "-q", "--verify", `${of}:${LIST}`]).catch(() => null), [was, is] = await Promise.all([blob(head), blob(tree)]);
      if (was && is && was !== is) {
        const [mine, both] = await Promise.all([was, is].map((b) => exec("git", ["-C", repo, "cat-file", "blob", b], { maxBuffer: 1 << 28 }).then((r) => r.stdout)));
        const whole = joined(both, mine);
        if (whole !== both) {
          writeFileSync(join(folder, "list"), whole);
          tree = await exchange(tree, [["100644", await git(["hash-object", "-w", "--no-filters", join(folder, "list")]), LIST]]);
        }
      }
      head = await git(["commit-tree", tree, "-p", head, "-p", theirs, "-m", `Merge ${branches[i]}`], { env: { ...process.env, ...who } });
      now[step] = { commit: head, lost: [...less].sort() };
      if (less.size) lost(branches[i], now[step].lost);
    }
    if (known) writeFileSync(known, JSON.stringify({ way, merges: now }));
    return head;
  } finally {
    rmSync(folder, { recursive: true, force: true });
  }
}

/** git in a checkout, under the desk's own name. `with` takes an environment first. */
export function checkout(site) {
  const call = (env, ...args) => run("git", ["-C", site, "-c", "user.name=The editor's desk", "-c", "user.email=desk@localhost", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", ...args], { env });
  return Object.assign((...args) => call(process.env, ...args), { with: call });
}

/** Merges the branches in the checkout itself, one after another. It takes minutes, and only an older git needs it. */
export async function oneByOne(site, there, branches, options, tell, lost = () => {}) {
  const git = (args) => there(...args), gone = `${site}.lost`, first = await there("rev-parse", "HEAD");
  for (const [i, branch] of branches.entries()) {
    tell("Putting the branches together", `${i + 1} of ${branches.length}`);
    writeFileSync(gone, "");
    const theirs = await there("rev-parse", `${branch}^{commit}`), env = { ...process.env, ...(await fitting(git, first, theirs, gone)) };
    let rows = [];
    try {
      await there.with(env, ...options, "merge", "-q", "--no-edit", "-X", "theirs", branch);
    } catch (e) {
      rows = (await there("ls-files", "-u", "-z")).split("\0").filter(Boolean);
      if (!rows.length) throw e;
    }
    const { files, less } = leftOver(rows, gone);
    for (const [mode, blob, path] of files.values()) {
      if (!blob) { await there("rm", "-q", "-f", "--ignore-unmatch", "--", path); continue; }
      await there("update-index", "--add", "--cacheinfo", `${mode},${blob},${path}`);
      await there("checkout", "--", path);
    }
    if (rows.length) await there("commit", "-q", "--no-edit");
    if (less.size) lost(branch, [...less].sort());
    const list = "web/components/study/objects.tsx", before = await there("show", `HEAD^1:${list}`).catch(() => "");
    const whole = joined(readFileSync(join(site, list), "utf8"), before);
    if (whole !== readFileSync(join(site, list), "utf8")) {
      writeFileSync(join(site, list), whole);
      await there("commit", "-qam", "Things that compute, from both sides");
    }
  }
}

/** The checkout, brought up to date with these pull requests. It returns those that lost lines in the site's shared code, with the files. `tell(step, detail)` is called as it goes. `made` asks for an earlier state instead: the commit to begin with and the heads that were merged into it, in their order. */
export async function gather(repo, site, pulls, tell, made = null) {
  const git = (...args) => run("git", ["-C", repo, ...args]);
  const there = checkout(site);
  tell("Fetching what was written");
  const branches = made ? made.heads : ["main", ...pulls.map((p) => p.branch)].map((b) => `origin/${b}`), first = made?.root ?? `origin/${BASE}`;
  if (!made) await git("fetch", "-q", "origin", ...[BASE, "online", "main", ...pulls.map((p) => p.branch)].map((b) => `+refs/heads/${b}:refs/remotes/origin/${b}`));
  if (existsSync(join(site, ".git"))) {
    await there("merge", "--abort").catch(() => {});
  } else {
    await git("worktree", "prune");
    await git("worktree", "add", "-q", "--detach", site, first);
  }
  const options = mergeOptions(join(site, "..", "unions"), true), less = [], lost = (branch, files) => { const p = pulls.find((x) => `origin/${x.branch}` === branch); if (p) less.push({ n: p.n, title: p.title, files }); };
  if (await inObjects(repo)) {
    const joinedUp = await together(site, first, branches, options, { known: join(site, "..", "merges.json"), tell: (i) => tell("Putting the branches together", `${i} of ${branches.length}`), lost });
    tell("Putting the files in place");
    // Only what is new is written. A file that stays as it is keeps its date, so that the next build can take it over.
    await there("checkout", "-q", "--detach", "-f", joinedUp);
  } else {
    await there("checkout", "-q", "--detach", "-f", first);
    await oneByOne(site, there, branches, options, tell, lost);
  }
  const order = join(site, "docs/proposals/levels/order.yaml");
  writeFileSync(order, onceEach(readFileSync(order, "utf8")));
  const readings = join(site, "library/developments");
  for (const name of readdirSync(readings)) if (name.endsWith(".md")) {
    const file = join(readings, name), text = readFileSync(file, "utf8"), whole = oneHead(text);
    if (whole !== text) writeFileSync(file, whole);
  }
  return less;
}

/** The site, built in the checkout, after everything else the computer has to do (`nice`). The packages are installed again only when their list has changed. */
export async function build(site, tell) {
  const web = join(site, "web"), stamp = `${site}.packages`, env = { ...process.env, NEXT_TELEMETRY_DISABLED: "1" };
  const wanted = createHash("sha256").update(readFileSync(join(web, "package-lock.json"))).digest("hex");
  if (!existsSync(join(web, "node_modules")) || !existsSync(stamp) || readFileSync(stamp, "utf8") !== wanted) {
    tell("Installing the site's packages");
    await long("nice", ["npm", "ci", "--no-audit", "--no-fund"], { cwd: web, env }, (line) => tell("Installing the site's packages", line));
    writeFileSync(stamp, wanted);
  }
  tell("Building the site");
  await long("nice", ["npm", "run", "build"], { cwd: web, env }, (line) => tell("Building the site", line));
}

/** A Python of 3.10 or later that has PyYAML. If there is none, the desk makes its own beside its sites, once. */
let found;
export const python = (folder) => (found ??= seek(join(folder, "python")).catch((e) => { found = undefined; throw e; }));
async function seek(own) {
  const fine = (which, what) => run(which, ["-c", `import sys; assert sys.version_info >= (3, 10); ${what}`]).then(() => true, () => false);
  const all = ["python3", "python3.14", "python3.13", "python3.12", "python3.11", "python3.10"];
  for (const p of [join(own, "bin", "python"), ...all]) if (await fine(p, "import yaml")) return p;
  for (const p of all) if (await fine(p, "import venv")) {
    await run(p, ["-m", "venv", own]);
    await run(join(own, "bin", "python"), ["-m", "pip", "install", "-q", "pyyaml"]);
    return join(own, "bin", "python");
  }
  throw new Error("The desk needs Python 3.10 or later. On a Mac: brew install python");
}

/** The texts, the levels and the numbers. */
export async function count(tools, site, file, tell, signal) {
  tell("Counting");
  const which = await python(join(site, ".."));
  mkdirSync(join(file, ".."), { recursive: true });
  const collect = () => long("nice", [which, join(tools, "collect.py"), site, file], { cwd: site, env: { ...process.env, ARCHE_GITHUB_STALE: "1" }, signal }, () => {});
  // A branch may be merged and deleted while its texts are being counted. The second time it is no longer asked for.
  await collect().catch((e) => { if (signal?.aborted) throw e; return collect(); });
}
