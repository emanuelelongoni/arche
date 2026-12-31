// Puts the formal statements of all certificates into web/.pack. Only `npm run build` reads this: see lean.ts.
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { brotliCompressSync, constants } from "node:zlib";
import { FILE, statementIn, type Packed } from "./lean";
import { atomTexts, ROOT } from "./repo";

/** The name and the file of a certificate, as its atom writes them. */
const RECORD = /^lean:\n((?:[ \t]+.*\n?)+)/m;
/** Writes the statements of all certificates, for a server that has no Lean beside it. Run by `npm run build`. */
export function packLean(): { statements: number; missing: number; bytes: number } {
  const wanted = new Map<string, Set<string>>();
  for (const [, text] of atomTexts()) {
    const rec = RECORD.exec(text)?.[1] ?? "";
    const of = (k: string) => new RegExp(`^\\s+${k}:\\s*['"]?([^\\s'"]+)`, "m").exec(rec)?.[1];
    const [file, name] = [of("path"), of("declaration")];
    if (file && name) wanted.set(file, (wanted.get(file) ?? new Set()).add(name));
  }
  const out: Packed = {};
  let missing = 0;
  for (const [file, names] of wanted) {
    const source = existsSync(path.join(ROOT, file)) ? readFileSync(path.join(ROOT, file), "utf8") : "";
    for (const name of names) {
      const s = statementIn(source, name);
      if (s) out[name] = [file, s.line, s.statement];
      else missing++;
    }
  }
  const data = brotliCompressSync(JSON.stringify(out), { params: { [constants.BROTLI_PARAM_QUALITY]: 9, [constants.BROTLI_PARAM_LGWIN]: 24 } });
  writeFileSync(FILE, data);
  return { statements: Object.keys(out).length, missing, bytes: data.length };
}
