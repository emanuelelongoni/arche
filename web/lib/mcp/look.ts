// Finding atoms and readings by what they say. The page /find looks only at titles, and most atoms have none.
import { developments } from "../developments";
import { gathered } from "../inquiries";
import { atomTexts } from "../repo";

export interface Hit {
  id: string;
  score: number;
}

const fold = (s: string) =>
  s
    .toLowerCase()
    .normalize("NFD")
    .replace(/\p{M}/gu, "")
    .replace(/[’']s\b/g, "")
    .match(/[\p{L}\p{N}]+/gu) ?? [];
/** "cosets" and "coset" are one word here. */
const stem = (w: string) => (w.length > 4 && w.endsWith("ies") ? `${w.slice(0, -3)}y` : w.length > 3 && w.endsWith("s") && !w.endsWith("ss") ? w.slice(0, -1) : w);
const words = (s: string) => fold(s).map(stem);

/** Words of the body that are looked at. What an atom is about stands at its beginning. */
const BODY = 700;
/** A word in the name of an atom says more than one in its text. */
const NAME = 4;

interface Index {
  ids: string[];
  /** For each word, the places of the atoms with it, each followed by its weight there. */
  at: Map<string, number[]>;
  long: number[];
  mean: number;
}
const g = globalThis as typeof globalThis & { __archeLook?: Index };

function index(): Index {
  if (g.__archeLook) return g.__archeLook;
  const x: Index = { ids: [], at: new Map(), long: [], mean: 0 };
  const add = (id: string, name: string, text: string) => {
    const count = new Map<string, number>();
    for (const w of words(name)) count.set(w, (count.get(w) ?? 0) + NAME);
    for (const w of words(text)) count.set(w, (count.get(w) ?? 0) + 1);
    const place = x.ids.push(id) - 1;
    let long = 0;
    for (const [w, n] of count) {
      long += n;
      const list = x.at.get(w);
      if (list) list.push(place, n);
      else x.at.set(w, [place, n]);
    }
    x.long.push(long);
  };
  for (const [id, text] of atomTexts()) {
    const field = (f: string) => new RegExp(`^${f}: *(?:[|>][-+]?\\n((?:  .*\\n|\\n)*)|(.*))`, "m").exec(text)?.slice(1).find(Boolean) ?? "";
    add(id, `${id} ${field("title")} ${field("gist")}`, field("body").slice(0, BODY));
  }
  for (const d of developments().values()) add(d.id, `${d.id} ${d.title}`, `${d.purpose} ${d.source.slice(0, 2 * BODY)}`);
  for (const d of gathered().values()) add(d.id, `${d.id} ${d.title}`, "");
  x.mean = x.long.reduce((a, b) => a + b, 0) / x.long.length;
  return (g.__archeLook = x);
}

/** The best answers first (BM25). `worth` multiplies what an answer counts; 0 leaves it out. */
export function look(asked: string, most: number, worth: (id: string) => number = () => 1): Hit[] {
  const x = index();
  const score = new Map<number, number>();
  for (const w of new Set(words(asked))) {
    const list = x.at.get(w);
    if (!list) continue;
    const many = list.length / 2;
    const rare = Math.log(1 + (x.ids.length - many + 0.5) / (many + 0.5));
    for (let i = 0; i < list.length; i += 2) {
      const n = list[i + 1];
      score.set(list[i], (score.get(list[i]) ?? 0) + (rare * n * 2.2) / (n + 1.2 * (0.25 + (0.75 * x.long[list[i]]) / x.mean)));
    }
  }
  // What an answer is worth takes a look into its file, so only the first few hundred are asked.
  const near: Hit[] = [];
  for (const [i, s] of [...score].sort((a, b) => b[1] - a[1])) {
    if (near.length >= Math.max(300, 4 * most)) break;
    const w = worth(x.ids[i]);
    if (w) near.push({ id: x.ids[i], score: s * w });
  }
  return near.sort((a, b) => b.score - a.score).slice(0, most);
}
