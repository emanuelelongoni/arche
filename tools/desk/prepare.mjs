// Everything that is written, in one throwaway checkout, with the site built there: the base branch, main and every open
// pull request that is not a draft. The folder is for looking only. Conflicts are settled roughly, and nothing in it is
// ever pushed.
import { execFile, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { promisify } from "node:util";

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
    child.on("close", (code) => (code ? fail(new Error(`${command} ${args[0]} failed:\n${all.slice(-3000)}`)) : done(all)));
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

/** What the desk cannot do without, said before anything begins. */
export async function ready() {
  if (Number(process.versions.node.split(".")[0]) < 22) throw new Error(`The desk needs Node 22 or later; this is ${process.version}. On a Mac: brew install node`);
  await run("git", ["--version"]).catch(() => { throw new Error("The desk needs git. On a Mac: xcode-select --install"); });
  await run("gh", ["--version"]).catch(() => { throw new Error("The desk needs GitHub's command line. On a Mac: brew install gh, then gh auth login"); });
  await run("gh", ["api", "repos/{owner}/{repo}", "--jq", ".id"], { cwd: import.meta.dirname }).catch(() => { throw new Error("GitHub does not let you in. Run: gh auth login"); });
}

/** The checkout, brought up to date. `tell(step, detail)` is called as it goes. */
export async function gather(repo, site, tell) {
  const git = (...args) => run("git", ["-C", repo, ...args]);
  const there = (...args) => run("git", ["-C", site, "-c", "user.name=The editor's desk", "-c", "user.email=desk@localhost", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", ...args]);
  tell("Fetching what was written");
  const open = JSON.parse(await run("gh", ["api", "repos/{owner}/{repo}/pulls?state=open&per_page=100"], { cwd: repo }));
  const pulls = open.filter((p) => !p.draft && !p.head.ref.startsWith("codex/") && p.head.repo?.full_name === p.base.repo.full_name);
  const branches = ["main", ...pulls.map((p) => p.head.ref)];
  await git("fetch", "-q", "origin", ...[BASE, "online", ...branches].map((b) => `+refs/heads/${b}:refs/remotes/origin/${b}`));
  if (existsSync(join(site, ".git"))) {
    await there("merge", "--abort").catch(() => {});
    await there("checkout", "-q", "--detach", "-f", `origin/${BASE}`);
  } else {
    await git("worktree", "prune");
    await git("worktree", "add", "-q", "--detach", site, `origin/${BASE}`);
  }
  // Style sheets and lists of checks grow at their ends: keep both sides.
  const unions = join(site, "..", "unions");
  writeFileSync(unions, "*.css merge=union\nweb/scripts/check-pages.mjs merge=union\n");
  const rough = [];
  for (const [i, branch] of branches.entries()) {
    tell("Putting the branches together", `${i + 1} of ${branches.length}`);
    try {
      await there("-c", `core.attributesFile=${unions}`, "merge", "-q", "--no-edit", "-X", "theirs", `origin/${branch}`);
    } catch (e) {
      // What is left is a file deleted on one side or added on both: the newer side counts.
      const files = (await there("diff", "--name-only", "--diff-filter=U")).split("\n").filter(Boolean);
      if (!files.length) throw e;
      for (const f of files) await there("checkout", "--theirs", "--", f).then(() => there("add", "--", f), () => there("rm", "-q", "--cached", "--", f));
      await there("commit", "-q", "--no-edit");
      rough.push(branch);
    }
  }
  const order = join(site, "docs/proposals/levels/order.yaml");
  writeFileSync(order, onceEach(readFileSync(order, "utf8")));
  return rough;
}

/** The site, built in the checkout. The packages are installed again only when their list has changed. */
export async function build(site, tell) {
  const web = join(site, "web"), stamp = join(site, "..", "packages"), env = { ...process.env, NEXT_TELEMETRY_DISABLED: "1" };
  const wanted = createHash("sha256").update(readFileSync(join(web, "package-lock.json"))).digest("hex");
  if (!existsSync(join(web, "node_modules")) || !existsSync(stamp) || readFileSync(stamp, "utf8") !== wanted) {
    tell("Installing the site's packages");
    await long("npm", ["ci", "--no-audit", "--no-fund"], { cwd: web, env }, (line) => tell("Installing the site's packages", line));
    writeFileSync(stamp, wanted);
  }
  tell("Building the site");
  await long("npm", ["run", "build"], { cwd: web, env }, (line) => tell("Building the site", line));
}

/** The texts, the levels and the numbers. Needs a Python of 3.10 or later; brings its own copy of PyYAML if there is none. */
export async function count(tools, site, file, tell) {
  tell("Counting");
  const own = join(site, "..", "python");
  const fine = (python, what) => run(python, ["-c", `import sys; assert sys.version_info >= (3, 10); ${what}`]).then(() => true, () => false);
  let python = null;
  for (const p of [join(own, "bin", "python"), "python3", "python3.14", "python3.13", "python3.12", "python3.11", "python3.10"]) if (await fine(p, "import yaml")) { python = p; break; }
  if (!python) {
    for (const p of ["python3", "python3.14", "python3.13", "python3.12", "python3.11", "python3.10"]) if (await fine(p, "import venv")) {
      await run(p, ["-m", "venv", own]);
      python = join(own, "bin", "python");
      await run(python, ["-m", "pip", "install", "-q", "pyyaml"]);
      break;
    }
  }
  if (!python) throw new Error("The desk needs Python 3.10 or later. On a Mac: brew install python");
  mkdirSync(join(file, ".."), { recursive: true });
  await long(python, [join(tools, "collect.py"), site, file], { cwd: site }, () => {});
}
