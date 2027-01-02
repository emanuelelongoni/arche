// What a reading or a page sets before the reader's hands beside its text: a proof on the bench, one statement in
// several settings, the questions for coming back, and how signs are read out loud. The formats are described in
// library/developments/README.md, "What the reader takes in hand".
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import type { World } from "../components/Worlds";
import type { BenchView, Without } from "./bench";
import { escapeHtml, inline, md } from "./render";
import { ROOT } from "./repo";
import { saidOfWords, wordsOf } from "./said";

const HANDS = path.join(process.cwd(), "components/study/hands");
/** What the words of a thing to work with say of its colours (lib/said.ts), read from its own file. */
export function saidOfHand(name: string): string {
  const file = path.join(HANDS, `${name}.tsx`);
  return existsSync(file) ? saidOfWords(wordsOf(readFileSync(file, "utf8"))) : "";
}

const load = <T>(...at: string[]): T | null => {
  const file = path.join(ROOT, "library", ...at);
  return existsSync(file) ? (parse(readFileSync(file, "utf8")) as T) : null;
};

interface RawBench extends BenchView {
  without: Record<string, Without>;
}
/** The proof of an atom on the bench, from `library/pages/<atom>.bench.yaml`. */
export function benchOf(atom: string): BenchView | null {
  const b = load<RawBench>("pages", `${atom}.bench.yaml`);
  return (
    b && {
      conditions: b.conditions.map((c) => ({ id: c.id, says: inline(c.says) })),
      lines: b.lines.map((l) => ({ says: inline(l.says), uses: l.uses })),
      without: Object.fromEntries(Object.entries(b.without).map(([k, w]) => [k, { instead: inline(w.instead), stands: w.stands, why: md(w.why), still: w.still ? md(w.still) : "", example: md(w.example) }])),
    }
  );
}

export function worldsOf(dev: string): World[] | null {
  const w = load<{ steps: string[]; worlds: { name: string; says: string; so?: string; proof: string[] }[] }>("developments", dev, "worlds.yaml");
  return w && w.worlds.map((x) => ({ name: x.name, says: md(x.says), so: x.so ? md(x.so) : "", proof: x.proof.map((p, i) => ({ name: w.steps[i], says: md(p) })) }));
}

export interface Again {
  ask: string;
  say: string;
}
/** The part of a page that has no heading: the statement itself. */
export const STATEMENT = "The statement";
/** The questions for coming back to a reading, or to the page of an atom, by the heading of their part. */
export function againOf(id: string, page = false): Map<string, Again> {
  const all = load<{ part: string; ask: string; say: string }[]>(...(page ? ["pages", `${id}.again.yaml`] : ["developments", id, "again.yaml"])) ?? [];
  return new Map(all.map((a) => [inline(a.part), { ask: md(a.ask), say: md(a.say) }]));
}

const ROW = /^(\$[^$]+\$)\s+\|\s+(.+)$/;
/** A note in the margin: each line a formula, and the words with which one says it. */
export function aloudHtml(text: string): string {
  const rows = text.split("\n").flatMap((l) => {
    const m = ROW.exec(l.trim());
    return m ? [`<span class="aloud__sign">${inline(m[1])}</span><span class="aloud__words">“${inline(m[2])}”</span>`] : l.trim() ? [`<span>${escapeHtml(l)}</span>`] : [];
  });
  return `<span class="aside aside--teach aloud" role="note"><span class="aside__p"><em class="aside__lead">Read it as</em></span>${rows.join("")}</span>`;
}
