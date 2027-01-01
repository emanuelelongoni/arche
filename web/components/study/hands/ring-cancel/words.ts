// Words in two letters D and J with DJ = 1. The letter on the right acts first.

export type Letter = "D" | "J";
/** Every word is equal to one with all J on the left: JⁱDʲ. */
export function reduce(w: Letter[]) {
  let [i, j] = [0, 0];
  for (const l of w) {
    if (l === "D") j++;
    else if (j) j--;
    else i++;
  }
  return { i, j };
}
/** Takes away the first D that stands directly before a J. */
export function shorten(w: Letter[]): Letter[] {
  const at = w.findIndex((l, k) => l === "D" && w[k + 1] === "J");
  return at < 0 ? w : [...w.slice(0, at), ...w.slice(at + 2)];
}
/** Where the word sends the rung k of the ladder, one letter after the other; null is 0. */
export const climb = (w: Letter[], k: number) => w.reduceRight<number | null>((at, l) => (at === null ? null : l === "J" ? at + 1 : at ? at - 1 : null), k);
