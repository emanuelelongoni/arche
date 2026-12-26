// What the page for visitors says of the library, counted when the site is built (scripts/pack.mjs), so that it is always true.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { developments } from "./developments";
import type { DrillView } from "./drill";
import { drillOf } from "./drills";
import { nextData } from "./next";
import { plainText } from "./render";
import { PACK, atomTexts, loadAtom, titled } from "./repo";

export interface Facts {
  readings: number;
  /** Subjects that have readings. */
  subjects: number;
  atoms: number;
  proofs: number;
  /** Proofs with a certificate in Lean. */
  certified: number;
  /** One statement and its proofs, by the ideas they are known for. */
  theorem: { id: string; title: string; proofs: { id: string; title: string; gist: string }[] };
  /** One for each day in turn: drills that ask for nothing but thought, each with the reading it is taken from. */
  questions: { drill: DrillView; href: string; title: string }[];
}
const THEOREM = "nt.primes.infinite";
const QUESTIONS = [
  "dev.ana.deriv.mean-value.two-cameras/two-runners",
  "dev.comb.graphs.eulerian.every-line-once/round-trip-on-the-cube",
  "dev.geo.affine.thales.without-a-ruler/a-lamp",
  "dev.ana.contract.converse.what-fixed-points-know/all-different",
  "dev.comb.tally.rules.same-number/second-loss",
  "dev.geo.between.hull.the-dog-is-home/from-side-to-side",
];
export const WELCOME = path.join(PACK, "welcome.json");

export function countFacts(): Facts {
  let atoms = 0;
  let proofs = 0;
  let certified = 0;
  for (const [, text] of atomTexts()) {
    atoms++;
    if (!/^kind: proof$/m.test(text)) continue;
    proofs++;
    if (/^lean:\n(?: .*\n)*?  declaration:/m.test(text)) certified++;
  }
  const readings = developments();
  return {
    readings: readings.size,
    subjects: nextData().subjects.length,
    atoms,
    proofs,
    certified,
    theorem: {
      id: THEOREM,
      title: loadAtom(THEOREM)!.title!,
      proofs: titled().filter((p) => p.kind === "proof" && p.id.startsWith(`${THEOREM}.`)).map((p) => ({ id: p.id, title: plainText(p.title), gist: plainText(loadAtom(p.id)?.gist ?? "") })),
    },
    questions: QUESTIONS.map((id) => {
      const of = id.slice(0, id.indexOf("/"));
      return { drill: drillOf(id)!, href: `/read/${of}`, title: plainText(readings.get(of)!.title) };
    }),
  };
}
let kept: Facts | undefined;
export const facts = (): Facts => (kept ??= existsSync(WELCOME) ? (JSON.parse(readFileSync(WELCOME, "utf8")) as Facts) : countFacts());
