// The state that a hand-off was made from, made again: node tools/desk/again.mjs <file with the hand-off> <new folder>
//
// Pull requests go on changing after the editor has said yes. The line "Versions: ..." of the hand-off names every commit
// behind it. This merges the same commits in the same order, as the desk did (prepare.mjs), and prints two commits: one for
// the texts and entries, one for the site itself, which is taken only from main and the working branch.
import { readFileSync, existsSync } from "node:fs";
import { join, resolve } from "node:path";
import { gather, mergeOptions, run } from "./prepare.mjs";

export function read(words) {
  const [, online, main, base, root, heads] = /^Versions: online (\w{40}), main (\w{40}), base (\w{40}), root (\w{40}), heads ((?:[0-9a-f]{12} ?)*)$/m.exec(words) ?? [];
  if (!online) throw new Error("This hand-off does not say which versions it was made from.");
  return { online, main, base, root, heads: heads.trim().split(" ").filter(Boolean) };
}

if (import.meta.main ?? process.argv[1] === import.meta.filename) {
  const [file, folder] = process.argv.slice(2), repo = resolve(import.meta.dirname, "../..");
  if (!file || !folder || existsSync(folder)) throw new Error("Usage: node tools/desk/again.mjs <file with the hand-off> <new folder>");
  const made = read(readFileSync(file, "utf8")), git = (...args) => run("git", ["-C", repo, ...args]);
  // Short names are found only among commits that are here, so everything open is fetched, and what pushes replaced by its full name.
  await git("fetch", "-q", "origin", "+refs/heads/*:refs/remotes/origin/*");
  await gather(repo, join(resolve(folder), "site"), [], (step, detail) => console.error(step, detail ?? ""), made);
  const texts = await git("-C", join(resolve(folder), "site"), "rev-parse", "HEAD");
  const tree = (await git(...mergeOptions(join(resolve(folder), "site-attributes")), "merge-tree", "--write-tree", "-X", "theirs", made.base, made.main)).split("\n")[0];
  const site = await git("-c", "user.name=The editor's desk", "-c", "user.email=desk@localhost", "commit-tree", tree, "-p", made.base, "-p", made.main, "-m", "The site as it was handed off");
  console.log(JSON.stringify({ online: made.online, texts, site }));
}
