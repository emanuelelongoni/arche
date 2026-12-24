// Archē's connector on this computer, to be tried before anything is online. Nothing is sent anywhere by it.
//
//   claude mcp add arche -- node <this checkout>/web/scripts/mcp.mjs
//   claude mcp add arche -- node <this checkout>/web/scripts/mcp.mjs --copy ~/Downloads/<copy from the desk>.json
//
// With a copy from /desk an assistant also sees what you did and wrote, and can keep notes. They go into a file
// beside the copy, which /desk can bring in; the copy itself is never changed.
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { registerHooks } from "node:module";
import path from "node:path";
import { parseArgs } from "node:util";

const web = path.join(import.meta.dirname, "..");
const { values: o } = parseArgs({ options: { copy: { type: "string" } } });
const copy = o.copy && path.resolve(o.copy);
process.chdir(web);
// Standard output belongs to the protocol.
console.log = console.error;

// The site's code leaves out the endings of files, as its bundler allows.
registerHooks({
  resolve(name, context, next) {
    try {
      return next(name, context);
    } catch (e) {
      if (/^\.\.?\//.test(name)) return next(`${name}.ts`, context);
      throw e;
    }
  },
  load: (url, context, next) => next(url, url.endsWith(".json") ? { ...context, importAttributes: { type: "json" } } : context),
});
const { serveStdio } = await import("@modelcontextprotocol/server/stdio");
const { loadSkills } = await import("@modelcontextprotocol/server/ext/skills/node");
const { archeServer } = await import("../lib/mcp/server.ts");
const { fromFile, toFile } = await import("../lib/study/backup.ts");

const papersOf = (file) => {
  const read = fromFile(readFileSync(file, "utf8"));
  if ("fault" in read) throw new Error(`${file}: ${read.fault}`);
  return read.papers;
};
const notes = copy && path.join(path.dirname(copy), "arche-notes.json");
const kept = () => (existsSync(notes) ? papersOf(notes) : []);
if (copy) papersOf(copy);
const desk = copy && {
  papers: async () => [...papersOf(copy), ...kept()],
  keep: async (p) => {
    writeFileSync(notes, toFile([...kept(), p]));
    return `Kept in ${notes}. It is not on the desk yet: the person brings this file in at https://www.arche.academy/desk.`;
  },
};
const skills = await loadSkills("lib/mcp/skills");
serveStdio(() => archeServer(desk || null, [skills]));
