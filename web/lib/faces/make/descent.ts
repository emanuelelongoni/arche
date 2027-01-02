import { plainText, plainTitle } from "../../render";
import { hasAtom, incoming, kindName, loadAtom } from "../../repo";
import type { DescentData, Rest } from "../data";

export const TOPS = ["nt.analytic.prime-number-theorem", "ana.conformal.mandelbrot-connected", "nt.reciprocity.reciprocity", "grp.amenable.banach-tarski", "ana.conformal.riemann"];
/** Where a theorem has several proofs the way down follows one: this one, or else the first. */
const ALONG: Record<string, string> = {
  "nt.reciprocity.reciprocity": "nt.reciprocity.reciprocity.proof-one-product-from-two-halves",
  // The first proof rests on Lagrange, which would rest on this again.
  "grp.actions.orbit-stabiliser-finite-count": "grp.actions.orbit-stabiliser.proof-count-fibres",
};

/** What an entry needs, and what one proof of it needs. */
function needs(id: string): string[] {
  const proofs = incoming(id).proofs;
  const of = [id, ...(proofs.includes(ALONG[id]) ? [ALONG[id]] : proofs.slice(0, 1))].flatMap((i) => loadAtom(i)?.requires ?? []).map((r) => r.atom);
  return [...new Set(of)].filter((x) => x !== id && hasAtom(x));
}

/** All that one entry rests on, in layers. A need that another one already brings along is left out. */
export function under(top: string, circle: (from: string, to: string) => void = () => {}): Rest[] {
  const on = new Map<string, string[]>();
  const above = new Set<string>();
  const order: string[] = [];
  const visit = (id: string) => {
    above.add(id);
    // Two entries may name each other. The way back up is no ground, but it means that a proof was chosen badly (ALONG).
    const list = needs(id).filter((x) => {
      if (above.has(x)) circle(id, x);
      return !above.has(x);
    });
    on.set(id, list);
    for (const x of list) if (!on.has(x)) visit(x);
    above.delete(id);
    order.push(id);
  };
  visit(top);
  order.reverse();
  const layer = new Map([[top, 0]]);
  for (const id of order) for (const x of on.get(id)!) layer.set(x, Math.max(layer.get(x) ?? 0, layer.get(id)! + 1));
  const below = new Map<string, Set<string>>();
  for (const id of [...order].reverse()) below.set(id, new Set(on.get(id)!.flatMap((x) => [x, ...below.get(x)!])));
  const list = order.sort((a, b) => layer.get(a)! - layer.get(b)!);
  const place = new Map(list.map((id, i) => [id, i]));
  return list.map((id) => ({
    id,
    kind: kindName(loadAtom(id)!.kind),
    title: plainTitle(id),
    gist: plainText(loadAtom(id)!.gist ?? ""),
    layer: layer.get(id)!,
    on: on.get(id)!.filter((x) => !on.get(id)!.some((y) => below.get(y)!.has(x))).map((x) => place.get(x)!),
  }));
}

export const descent = () => ({ descent: TOPS.filter(hasAtom).map((top) => under(top)) satisfies DescentData });
