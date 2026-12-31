import { inline, plainText } from "../../render";
import { incoming, loadAtom } from "../../repo";
import type { FalseClaim } from "../data";

export const CLAIMS = [
  "nt.squares.false-three",
  "geo.affine.false-disjoint-parallel",
  "logic.automata.false-intersection",
  "prob.independence.false-disjoint",
  "lin.rank.false-ab-ba",
  "nt.approx.false-power",
  "top.dimension.false-continuous",
  "comb.walks.false-count",
  "logic.models.false-finite",
  "top.morse.false-collapsible",
  "set.numbers.false-all-equal",
];

/** Each claim in its own words, with what refutes it in one sentence. One without a witness is left out. */
export function struck() {
  const out: FalseClaim[] = [];
  for (const id of CLAIMS) {
    const claim = loadAtom(id);
    const why = incoming(id).witnesses.map((w) => loadAtom(w)?.gist).find(Boolean);
    if (claim?.kind === "refuted-claim" && why) out.push({ id, html: inline(claim.body).replace(/<\/?a\b[^>]*>/g, ""), why: plainText(why) });
  }
  return { struck: out };
}
