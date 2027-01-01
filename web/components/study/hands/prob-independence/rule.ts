/** Four tosses as a tree. A place is the word of the tosses so far; the reader stops at some of them, and always after four. */
export const LAST = 4;
export const fortune = (w: string) => [...w].reduce((a, c) => a + (c === "H" ? 1 : -1), 0);

/** All places that are reached when one stops at the chosen ones. */
export function reached(stop: Set<string>) {
  const out: { word: string; end: boolean }[] = [];
  const go = (w: string) => {
    const end = w.length === LAST || stop.has(w);
    out.push({ word: w, end });
    if (!end) for (const c of "TH") go(w + c);
  };
  go("");
  return out;
}
/** In sixteenths: the average win, the average number of tosses and the chance to be ahead. Then what the good evenings add to the average, and what the bad ones take from it. */
export function sums(stop: Set<string>) {
  let [win, tosses, ahead] = [0, 0, 0];
  let [won, lost] = [0, 0];
  for (const { word, end } of reached(stop)) {
    if (!end) continue;
    const w = 2 ** (LAST - word.length);
    win += w * fortune(word);
    tosses += w * word.length;
    if (fortune(word) > 0) ahead += w;
    won += w * Math.max(0, fortune(word));
    lost += w * Math.max(0, -fortune(word));
  }
  return { win, tosses, ahead, won, lost };
}
/** Stop as soon as the test holds, looking only at the tosses so far. */
export function when(test: (w: string) => boolean) {
  const stop = new Set<string>();
  const go = (w: string) => {
    if (test(w)) return void stop.add(w);
    if (w.length < LAST - 1) for (const c of "TH") go(w + c);
  };
  go("");
  return stop;
}
