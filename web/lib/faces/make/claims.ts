import { inline, plainText } from "../../render";
import { incoming, loadAtom } from "../../repo";
import type { FalseClaim } from "../data";

export const CLAIMS = [
  "nt.squares.false-three",
  "geo.lattice.false-symmetric",
  "prob.independence.false-disjoint",
  "lin.rank.false-ab-ba",
  "nt.approx.false-power",
  "top.dimension.false-continuous",
  "comb.walks.false-count",
  "ana.hilbert.false-eigenvalue",
  "geo.between.false-closed-hull",
  "ana.lebesgue.false-staircase",
  "logic.models.false-finite",
  "top.morse.false-collapsible",
];

/** Each claim in its own words, with what refutes it in one sentence. One without a witness is left out, and so is one that says more than the claim. */
export function struck() {
  const out: FalseClaim[] = [];
  for (const id of CLAIMS) {
    const claim = loadAtom(id);
    const why = incoming(id).witnesses.map((w) => loadAtom(w)?.gist).find(Boolean);
    if (claim?.kind === "refuted-claim" && why && !/\n\s*\n/.test(claim.body.trim())) out.push({ id, html: inline(claim.body).replace(/<\/?a\b[^>]*>/g, ""), why: plainText(why) });
  }
  return { struck: out };
}
