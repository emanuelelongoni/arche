// The search of the site and of the connector: from what somebody typed to the pages that answer it, the best first.
// It asks no service. First every page gets a score from its words and formulas; then the best few hundred are
// compared with the question name by name and formula by formula.
import { begin, failure } from "../diagnostics/probe";
import other from "../../data/names.json";
import { partsOf, pieces, shortNames, signs } from "./formula";
import { index, type Doc, type Index } from "./index";
import { nearness } from "./meaning";
import { distance, fold, isSmall, stem, words } from "./words";

export interface Hit {
  doc: Doc;
  score: number;
}
export interface Answer {
  hits: Hit[];
  /** What was looked for in place of a word that the library does not know. */
  instead: { typed: string; taken: string }[];
}
export interface Options {
  most?: number;
  /** Only these kinds. */
  kinds?: ReadonlySet<string>;
  /** The last word may be unfinished, as it is while somebody types. */
  typing?: boolean;
  /** How near each page is to the question in meaning. See meaning.ts. */
  near?: Float32Array | null;
}

/** Somebody who asks for a theorem wants it before the many proofs and exercises that use its words. */
const WORTH: Record<string, number> = { statement: 1, definition: 1.03, reading: 1, object: 0.95, construction: 0.95, representation: 0.95, technique: 0.95, inquiry: 0.9, subject: 1, family: 0.8, chapter: 0.85, page: 1, example: 0.85, "refuted-claim": 0.85, "reading to come": 0.7, comparison: 0.62, explanation: 0.6, problem: 0.62, proof: 0.55, witness: 0.55 };
/** Words that say what kind of page is wanted. */
const ASKED: [RegExp, string[]][] = [
  [/\b(?:proofs?|prove|proving) (?:of|that|for)\b|\bproofs?$/, ["proof", "comparison"]],
  [/\b(?:problems?|exercises?|drills?|questions?) (?:about|on|of|for|with|in)\b|\b(?:problems?|exercises?)$/, ["problem"]],
  [/\bexamples? (?:of|for|about)\b|\bexamples?$/, ["example"]],
  [/\b(?:false claims?|counter-?examples?|misconceptions?|mistakes?) (?:about|to|of|for|in)\b|\b(?:false claims?|counter-?examples?)$/, ["refuted-claim", "witness"]],
  [/^(?:what (?:is|are)|define|definition of|meaning of)\b|\bdefinition$/, ["definition", "object"]],
  [/\breadings? (?:about|on|of)\b/, ["reading"]],
];
/** Whoever asks whether something holds may be answered by a false claim. Whoever asks why it holds is only confused by one. */
const WHETHER = /^(?:is|are|was|does|do|can|could|must|has|have|will|should)\b|\bconverse\b|\bwithout\b|\bfails?\b|\b(?:false|wrong|true)\b|\bcounter-?examples?\b/;
const WHY = /^(?:why|how|prove|proof|show)\b/;
const SAME = Object.entries(other.same as Record<string, string>)
  .sort((a, b) => b[0].length - a[0].length)
  .map(([from, to]) => [new RegExp(`(?<![\\w-])${from.replace(/[ -]/g, "[ -]?")}(?![\\w-])`, "g"), to] as const);

/** Kinds whose names are names of things in mathematics. */
const TITLED = new Set(["statement", "definition", "object", "construction", "technique", "subject", "family", "page", "inquiry"]);

const find = (terms: string[], w: string): number => {
  let [a, b] = [0, terms.length];
  while (a < b) {
    const m = (a + b) >> 1;
    if (terms[m] < w) a = m + 1;
    else b = m;
  }
  return a;
};

/** One word of the question, with the words of the library that stand for it and how well. */
interface Asked {
  as: Map<string, number>;
  rare: number;
}

const rarity = (x: Index, many: number) => Math.log(1 + (x.docs.length - many + 0.5) / (many + 0.5));
const many = (x: Index, i: number) => x.first[i + 1] - x.first[i];

let inNames: { of: Index; words: Set<string> } | undefined;
/** Whether something in the library is called by this word. "Switch" and "metaphysically" are rare as well, but say less about what is meant. */
function names(x: Index, term: string): boolean {
  if (inNames?.of !== x) inNames = { of: x, words: new Set(x.docs.flatMap((d) => (TITLED.has(d.kind) ? d.called.flatMap((c) => c.split(" ")) : []))) };
  return inNames.words.has(term);
}

/** Roughly how a word sounds: "sillow" and "sylow" are alike. */
const sound = (w: string) => w.replace(/ph/g, "f").replace(/y/g, "i").replace(/ck|q/g, "k").replace(/(.)\1+/g, "$1");

let docsById: { of: Index; docs: Map<string, Doc> } | undefined;
const byId = (x: Index) => (docsById?.of === x ? docsById : (docsById = { of: x, docs: new Map(x.docs.map((d) => [d.id, d])) })).docs;

/** Words of the library that are as good as spelled like it. */
function near(x: Index, typed: string): [string, number][] {
  const most = typed.length < 4 ? 0 : typed.length < 8 ? 1 : 2;
  if (!most) return [];
  const own = stem(typed);
  const heard = sound(typed);
  const out: [number, number][] = [];
  for (let i = 0; i < x.terms.length; i++) {
    const w = x.written[i];
    if (!w || Math.abs(w.length - typed.length) > most + 2) continue;
    // Hardly anybody mistakes the first letter.
    const d = Math.min(distance(typed, w, most), distance(own, x.terms[i], most), sound(w) === heard ? 0.7 : 9) + (w[0] === typed[0] ? 0 : 0.6);
    if (d <= most) out.push([i, d - 0.12 * Math.log(many(x, i))]);
  }
  return out
    .sort((a, b) => a[1] - b[1])
    .slice(0, 3)
    .map(([i], n) => [x.terms[i], n ? 0.45 : 0.8]);
}

function understand(x: Index, text: string, typing: boolean, instead: Answer["instead"]): Asked[] {
  const typed = (fold(text).replace(/'s\b/g, "").replace(/\bnon[- ](?=[a-z]{4})/g, "non").match(/[\p{L}\p{N}]+/gu) ?? []) as string[];
  const big = typed.filter((w) => !isSmall(stem(w)));
  const use = big.length ? big : typed;
  const last = typing && !/\s$/.test(text) ? use.at(-1) : undefined;
  return use.map((w, i) => {
    const as = new Map<string, number>();
    const put = (term: string, how: number) => as.set(term, Math.max(as.get(term) ?? 0, how));
    const s = stem(w);
    const at = find(x.terms, s);
    const there = x.terms[at] === s ? many(x, at) : 0;
    if (there) put(s, 1);
    if (w === last && w.length > 1) {
      // What an unfinished word may become. The commonest are the likeliest.
      const ends: [string, number][] = [];
      for (let j = find(x.terms, w); j < x.terms.length && x.terms[j].startsWith(w); j++) if (x.written[j]) ends.push([x.terms[j], many(x, j)]);
      for (const [t, n] of ends.sort((a, b) => b[1] - a[1]).slice(0, 40)) put(t, there > 20 ? 0.35 : 0.65 + 0.2 * (n / (n + 40)));
    }
    if (w.length > 8 && w.startsWith("non")) put(stem(w.slice(3)), 0.4);
    const joined = i ? stem(use[i - 1] + w) : "";
    if (joined && x.terms[find(x.terms, joined)] === joined) put(joined, 0.9);
    if (there < 2 && as.size <= (there ? 1 : 0)) {
      const some = near(x, w);
      for (const [t, how] of some) put(t, how);
      if (some.length && !there) instead.push({ typed: w, taken: x.written[find(x.terms, some[0][0])] });
    }
    let n = 0;
    for (const [t, how] of as) if (how >= 0.6) n = Math.max(n, many(x, find(x.terms, t)));
    return { as, rare: rarity(x, n || 1) * ([...as.keys()].some((t) => names(x, t)) ? 1 : 0.4) };
  });
}

/** Adds to `into` what each page has of a word: the best of the words that stand for it. */
function gather(x: Index, words: Asked[], into: Float32Array, times: number) {
  const best = new Float32Array(x.docs.length);
  for (const w of words) {
    const touched: number[] = [];
    for (const [t, how] of w.as) {
      const i = find(x.terms, t);
      if (x.terms[i] !== t) continue;
      for (let k = x.first[i]; k < x.first[i + 1]; k++) {
        const s = (x.weight[k] / 255) * how;
        const d = x.at[k];
        if (!best[d]) touched.push(d);
        if (s > best[d]) best[d] = s;
      }
    }
    for (const d of touched) (into[d] += best[d] * w.rare * times), (best[d] = 0);
  }
}

/** How well a name answers, from 0 to 1, or a little more if it is the very thing that was typed. */
function named(x: Index, called: string[], asked: Asked[], whole: string[], typing: boolean): number {
  const all = asked.reduce((s, w) => s + w.rare, 0) || 1;
  let best = 0;
  called.forEach((name, nth) => {
    if (typing && name.startsWith(whole[0]) && whole[0].length > 1) best = Math.max(best, (name === whole[0] ? 1.25 : 0.8 + 0.25 * (whole[0].length / name.length)) * (nth ? 0.97 : 1));
    else if (whole.includes(name)) best = Math.max(best, nth ? 1.2 : 1.25);
    const has = name.split(" ");
    let mine = 0;
    let at = -2;
    let row = 0;
    const used = new Set<number>();
    for (const w of asked) {
      let [how, where] = [0, -2];
      has.forEach((t, i) => {
        const h = used.has(i) ? 0 : (w.as.get(t) ?? 0);
        if (h > how || (h === how && h && i === at + 1)) [how, where] = [h, i];
      });
      if (!how) continue;
      used.add(where);
      mine += how * w.rare;
      if (where === at + 1) row++;
      at = where;
    }
    if (!mine) return;
    // Words of the name that were not asked for make it less likely to be meant.
    let rest = 0;
    has.forEach((t, i) => {
      if (used.has(i) || isSmall(t)) return;
      const j = find(x.terms, t);
      rest += Math.min(6, rarity(x, x.terms[j] === t ? many(x, j) : 1));
    });
    const cover = mine / all;
    const inRow = asked.length > 1 ? row / (asked.length - 1) : 1;
    best = Math.max(best, cover * (0.55 + 0.45 * (mine / (mine + rest))) * (0.85 + 0.15 * inRow) * (nth ? 0.96 : 1));
  });
  return best;
}

/** How much of the formula that was asked for stands in one formula of a page. */
function written(rows: string, asked: { parts: Map<string, number>; all: number; long: number }[]): number {
  if (!asked.length || !rows) return 0;
  const formulas = rows.split("\n").map((r) => r.split(" "));
  let sum = 0;
  for (const a of asked) {
    let best = 0;
    for (const f of formulas) {
      let mine = 0;
      for (const p of new Set(pieces(f))) mine += a.parts.get(p) ?? 0;
      best = Math.max(best, (mine / a.all) * (0.8 + 0.2 * Math.min(1, a.long / f.length)));
    }
    sum += best;
  }
  return sum / asked.length;
}

/** The search with everything that it has. */
export async function answer(asked: string, options: Options = {}): Promise<Answer> {
  // One unfinished word has no meaning yet.
  const enough = asked.trim().length > 3 && (/\s\S/.test(asked.trim()) || !options.typing);
  const end = begin("search");
  try {
    const near = enough ? await nearness(asked.slice(0, 300), index().docs) : null;
    const result = search(asked, { ...options, near });
    end?.(!enough ? "skipped" : near ? "ok" : "fallback");
    return result;
  } catch (e) {
    end?.(failure(e));
    throw e;
  }
}

/** The places of the greatest numbers. */
function nearest(of: Float32Array, most: number, fits: (i: number) => boolean): number[] {
  const some: number[] = [];
  of.forEach((v, i) => v > 0.35 && fits(i) && some.push(i));
  return some.sort((a, b) => of[b] - of[a]).slice(0, most);
}

/** How many words two rows share in the same order: "normal in characteristic" is not "characteristic in normal". */
function inOrder(a: string[], b: string[]): number {
  let row = new Array<number>(b.length + 1).fill(0);
  for (const w of a) {
    const next = [0];
    b.forEach((v, j) => next.push(v === w ? row[j] + 1 : Math.max(row[j + 1], next[j])));
    row = next;
  }
  return row[b.length];
}

/** Things in mathematics that the question names, by their ids, with how well it names each. */
function namesakes(x: Index, score: Float32Array, how: (d: Doc) => number): Map<string, number> {
  const some: number[] = [];
  score.forEach((s, i) => s > 0.02 && ["statement", "definition", "object", "construction"].includes(x.docs[i].kind) && some.push(i));
  const all = some
    .sort((a, b) => score[b] - score[a])
    .slice(0, 60)
    .map((i) => [x.docs[i].id, how(x.docs[i])] as const);
  const top = Math.max(0, ...all.map(([, h]) => h));
  return new Map(all.filter(([, h]) => h > 0.8 && h > top - 0.15));
}

/** The first `most`, with one of several false claims that say nearly the same. */
function apart<H extends Hit>(hits: H[], most: number): H[] {
  const out: H[] = [];
  const said: string[][] = [];
  for (const h of hits) {
    if (out.length === most) break;
    if (h.doc.kind === "refuted-claim") {
      const mine = h.doc.called[0]?.split(" ") ?? [];
      if (said.some((s) => inOrder(s, mine) >= 0.75 * Math.max(s.length, mine.length))) continue;
      said.push(mine);
    }
    out.push(h);
  }
  return out;
}

export function search(asked: string, { most = 20, kinds, typing = false, near: close }: Options = {}): Answer {
  const x = index();
  const instead: Answer["instead"] = [];
  // Nobody counts the nines of 0.99999.
  const { text, formulas } = partsOf(asked.slice(0, 300).replace(/(\.\d*?)(\d)\2{3,}/g, "$1$2$2$2"));
  let plain = fold(text).replace(/[?!.,;:]+(?=\s|$)/g, " ").replace(/\s+$/, /\s$/.test(asked) ? " " : "");
  const whole = [words(`${text} ${formulas.join(" ")}`, false).join(" ")];

  const whether = WHETHER.test(plain.trim());
  const why = WHY.test(plain.trim()) && !whether;
  const wanted = new Set<string>();
  for (const [how, k] of ASKED) {
    const m = how.exec(plain.trim());
    if (!m) continue;
    const less = plain.replace(m[0], " ");
    if (!formulas.length && !words(less).some((w) => !isSmall(w))) continue;
    k.forEach((y) => wanted.add(y));
    plain = less;
    break;
  }
  whole.push(words(plain, false).filter((w) => !isSmall(w)).join(" "));
  // The same thing under another name: the question is asked in both ways, and the better answer counts.
  let also = plain;
  for (const [from, to] of SAME) also = also.replace(from, to);
  const ways = [understand(x, plain, typing, instead)];
  if (also !== plain) ways.push(understand(x, also, false, []));
  if (also !== plain) whole.push(words(also, false).filter((w) => !isSmall(w)).join(" "));
  const short = formulas.flatMap(shortNames);
  if (short.length) ways.forEach((w) => w.push(...short.map((s) => ({ as: new Map([[s, 1]]), rare: rarity(x, many(x, find(x.terms, s)) || 1) }))));

  const score = new Float32Array(x.docs.length);
  ways.forEach((w) => {
    const all = w.reduce((s, y) => s + y.rare, 0);
    if (!all) return;
    const one = new Float32Array(x.docs.length);
    gather(x, w, one, 1 / all);
    one.forEach((s, i) => s > score[i] && (score[i] = s));
  });
  const wantedFormulas = formulas.flatMap((f) => {
    const row = signs(f);
    const parts = new Map<string, number>();
    let all = 0;
    for (const p of new Set(pieces(row))) {
      const i = find(x.terms, p);
      const rare = rarity(x, x.terms[i] === p ? many(x, i) : 1) * (p[0] === "$" ? 1 : 0.8);
      parts.set(p, rare);
      all += rare;
    }
    return all ? [{ parts, all, long: row.length }] : [];
  });
  const share = wantedFormulas.length ? (ways[0].length > short.length ? 0.6 : 0.95) : 0;
  if (share) {
    for (let i = 0; i < score.length; i++) score[i] *= 1 - share;
    for (const f of wantedFormulas) gather(x, [...f.parts].map(([p, rare]) => ({ as: new Map([[p, 1]]), rare })), score, share / f.all / wantedFormulas.length);
  }

  const doubt = whether || wanted.has("refuted-claim") || !!kinds?.has("refuted-claim");
  const worth = (d: Doc) => (WORTH[d.kind] ?? 0.8) * (d.kind === "refuted-claim" ? (why ? 0.8 : whether ? 1.15 : 1) : 1) * (wanted.has(d.kind) ? (["definition", "object"].includes(d.kind) ? 1.12 : d.kind === "problem" ? 3 : 2.2) : 1) * (1 + 0.045 * Math.log2(1 + d.used));
  const first: number[] = [];
  score.forEach((s, i) => s > 0.02 && (!kinds || kinds.has(x.docs[i].kind)) && first.push(i));
  const rough = new Float32Array(score.length);
  for (const i of first) rough[i] = score[i] * worth(x.docs[i]);
  first.sort((a, b) => rough[b] - rough[a]);
  const best = first.slice(0, 300);
  // "Exercises on Lagrange's theorem": the exercises of what was named, whether or not they say its name.
  const only = !!kinds?.has("problem") && !kinds.has("statement");
  const things = only || wanted.has("problem") ? namesakes(x, score, (d) => Math.max(...ways.map((w) => named(x, d.called, w, whole, false)))) : null;
  if (things?.size) {
    const there = new Set(best);
    x.docs.forEach((d, i) => d.kind === "problem" && !there.has(i) && (!kinds || kinds.has("problem")) && d.trains?.some((t) => things.has(t)) && best.push(i));
  }
  // What only its meaning brings here is compared like the rest.
  const said = new Set(best);
  // A question of which no word is known has no answer here, however near something may seem.
  if (close && best.length) for (const i of nearest(close, 60, (i) => !said.has(i) && (!kinds || kinds.has(x.docs[i].kind)))) best.push(i);
  const hits = best.map((i, n): Hit & { at: number } => {
    const doc = x.docs[i];
    const name = Math.max(...ways.map((w) => named(x, doc.called, w, whole, typing)));
    // A proof of what was named is meant before a proof that only uses it.
    const of = wanted.has("proof") && doc.kind === "proof" ? byId(x).get(doc.id.replace(/\.proof.*$/, "")) : undefined;
    let s = score[i] + 0.9 * (of ? Math.max(name, ...ways.map((w) => named(x, of.called, w, whole, false))) : name);
    // Its own name still counts, and an exercise written for the thing itself counts more than one that uses it.
    if (things && doc.kind === "problem") s += Math.max(0, ...(doc.trains ?? []).map((t, k) => (things.get(t) ?? 0) * (doc.id.startsWith(`x.${t}.`) ? 0.7 : k < (doc.most ?? 0) ? 0.6 : 0.45)));
    if (share && n < 120) s += 1.2 * written(x.rows()[i], wantedFormulas);
    return { doc, score: s * worth(doc), at: i };
  });
  if (close) {
    // A name is best found by its words. The longer a question, the more its meaning counts.
    const asks = ways[0].length;
    const much = share > 0.9 ? 0 : asks > 3 ? 1 : asks > 2 ? 0.6 : 0.3;
    const top = Math.max(0.3, ...hits.map((h) => h.score));
    // The model for meaning takes a false claim for the theorem that it is nearly.
    for (const h of hits) h.score = h.score / top + much * (h.doc.kind === "refuted-claim" && !doubt ? 0.3 : 1) * Math.max(0, (close[h.at] - 0.3) / 0.7);
  }
  return { hits: apart(hits.sort((a, b) => b.score - a.score), most).map(({ doc, score }) => ({ doc, score })), instead };
}
