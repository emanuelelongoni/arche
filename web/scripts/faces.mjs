// Writes what the faces of Reference show into public/faces: lib/faces. `npm run build` runs it, so it is always the library as it is.
//   node scripts/faces.mjs [face …]
import "./hooks.mjs";
import { mkdirSync, writeFileSync } from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const { MAKERS } = await import("../lib/faces/make/all.ts");
const OUT = path.join(import.meta.dirname, "..", "public", "faces");

export function writeFaces(names = Object.keys(MAKERS)) {
  mkdirSync(OUT, { recursive: true });
  let size = 0;
  for (const name of names)
    for (const [file, data] of Object.entries(MAKERS[name]())) {
      const text = JSON.stringify(data);
      writeFileSync(path.join(OUT, `${file}.json`), text);
      size += text.length;
    }
  return `${names.length} faces of Reference, ${(size / 1e6).toFixed(1)} MB`;
}
if (import.meta.url === pathToFileURL(process.argv[1]).href) console.log(writeFaces(process.argv.length > 2 ? process.argv.slice(2) : undefined));
