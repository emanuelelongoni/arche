// Counts what the reader had to put right in what was read of their handwriting.
//   node scripts/measure-reading.mjs <copy>      a copy downloaded from /desk; nothing is sent anywhere
// Only handwriting that the reader has confirmed counts. A mistake that they overlooked is not found.
import { readFileSync } from "node:fs";
import { fromFile } from "../lib/study/backup.ts";

const file = process.argv[2];
if (!file) throw new Error("Name the copy downloaded from /desk.");
const read = fromFile(readFileSync(file, "utf8"));
if ("fault" in read) throw new Error(read.fault);
const flat = (s) => s.replace(/\s+/g, " ").trim();
const lines = read.papers.flatMap((p) => (p.answer?.hand?.read?.checked ? p.answer.hand.read.lines.map((l) => ({ ...l, id: p.id })) : []));
const wrong = lines.filter((l) => flat(l.said) !== flat(l.text));
console.log(`${lines.length} lines confirmed in ${new Set(lines.map((l) => l.id)).size} answers; ${wrong.length} were put right.`);
for (const l of wrong) console.log(`\n${l.id}\n  read:    ${flat(l.said) || "(nothing)"}\n  written: ${flat(l.text) || "(nothing)"}`);
