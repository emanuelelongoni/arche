import { plainText } from "../../render";
import { titled } from "../../repo";
import { listed } from "../../subjectKeys";
import type { Hinge } from "../data";

/** The words that it offers first: those on which a sentence turns. */
export const WORDS = ["never", "without", "almost", "only", "nothing", "every", "same", "once", "inside", "between", "enough", "always"];
const LONGEST = 44;
/** Titles that say too much or too little where nothing stands beside them. */
export const LEFT_OUT = new Set(["ana.lebesgue.unique", "ring.comm.false-avoidance.witness", "top.built.initial"]);

/** Always the same number for the same title, so that a build takes the same half. */
const mixed = (s: string) => [...s].reduce((h, c) => Math.imul(h ^ c.charCodeAt(0), 16777619) >>> 0, 2166136261);
const wordsOf = (s: string) => s.toLowerCase().split(/[^\p{L}\p{N}’'-]+/u);

/** Short titles in plain words: all that have one of the first words, and half of the others, so that it stays light. No false claim, but for questions. */
export function hinge() {
  const titles = titled()
    .filter((a) => !a.id.startsWith("x.") && listed(a.id.split(".")[0]) && a.kind !== "problem" && a.kind !== "solution" && !a.title.includes("$") && !LEFT_OUT.has(a.id))
    .map((a) => ({ id: a.id, kind: a.kind, title: plainText(a.title).replace(/\s+/g, " ").trim() }))
    .filter(({ kind, title }) => kind !== "refuted-claim" || title.endsWith("?"))
    .filter(({ title }) => title.length <= LONGEST && title.split(" ").length > 2 && /^[\p{Script=Latin}0-9 ,.'’?:;()*–-]+$/u.test(title) && !/ \p{L}$/u.test(title))
    .filter(({ id, title }) => wordsOf(title).some((w) => WORDS.includes(w)) || mixed(id) % 2 === 0)
    .map(({ id, title }): [string, string] => [id, title]);
  const out: Hinge = { words: WORDS.filter((w) => titles.filter(([, t]) => wordsOf(t).includes(w)).length > 5), titles };
  return { hinge: out };
}
