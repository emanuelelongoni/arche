// Techniques: by what somebody wants to do, and the proofs in which each is at work. Server only.
// Which proof makes which move stands in the proof, under `techniques`; nothing here is written twice.
import { parse } from "yaml";
import { developments } from "./developments";
import { bodyUnderTitle, inline, isUntitled, labelHtml, plainTitle } from "./render";
import { hasAtom, incoming, loadAtom, readText } from "./repo";
import { choices, shuffled, type Known } from "./recognise";
import { subjectOf } from "./subjects";
import { said } from "./theorem";

const noLinks = (html: string) => html.replace(/<\/?a\b[^>]*>/g, "");
const short = (md: string) => noLinks(inline(md));

export interface Situation {
  id: string;
  title: string;
  about: string;
  techniques: string[];
}
let all: Situation[] | undefined;
/** What somebody may want to do, each with the techniques that may help: library/techniques/situations.yaml. */
export const situations = (): Situation[] => (all ??= parse(readText("library/techniques", "situations.yaml")) as Situation[]);
/** The techniques that serve in any subject. */
export const shared = (): string[] => situations().flatMap((s) => s.techniques);

/** What one sees before one knows which technique it is. */
export const cueOf = (id: string) => short(loadAtom(id)?.details?.cue ?? "");
export const gistOf = (id: string) => short(loadAtom(id)?.gist ?? "");

/** A technique at work in a proof. */
export interface Occurrence {
  proof: string;
  /** What is proved. */
  about: string;
  title: string;
  /** What plays which part, as a sentence, or nothing where the library has only the number of a step. */
  how: string;
  /** 1 for a model of the technique, 3 where one has to look for the likeness. */
  distance: number;
  subject: { key: string; title: string };
}

/** Older citations are only the name of a place in the proof. */
export const isSentence = (s: string) => s.length > 24 && /[.!?]$/.test(s.trim());

/** Where a technique is at work, the clearest first. */
export function occurrences(technique: string): Occurrence[] {
  const out: Occurrence[] = [];
  const seen = new Set<string>();
  for (const proof of incoming(technique).atWork) {
    const a = loadAtom(proof);
    const about = a?.proves;
    if (!about || !hasAtom(about)) continue;
    const tags = (a.techniques ?? []).filter((t) => t?.atom === technique);
    const tag = tags.find((t) => isSentence(t.citation ?? "")) ?? tags[0];
    // Two proofs of one theorem that make the same move say the same thing here.
    if (!tag || seen.has(about)) continue;
    seen.add(about);
    out.push({ proof, about, title: labelHtml(about), how: isSentence(tag.citation ?? "") ? short(tag.citation!) : "", distance: tag.distance ?? 2, subject: subjectOf(about) });
  }
  const bare = new Map(out.map((o) => [o.about, isUntitled(o.about)]));
  return out.sort((x, y) => x.distance - y.distance || Number(bare.get(x.about)) - Number(bare.get(y.about)) || x.about.localeCompare(y.about));
}

/** The first of each subject before the second of any, so that the beginning of the list shows how far the technique goes. */
export function acrossSubjects(list: Occurrence[]): Occurrence[] {
  const turn = new Map<string, number>();
  return list
    .map((o) => {
      const n = turn.get(o.subject.key) ?? 0;
      turn.set(o.subject.key, n + 1);
      return { o, n };
    })
    .sort((x, y) => x.n - y.n)
    .map(({ o }) => o);
}

/** The same technique far from here: the clearest occurrences in other subjects. */
export const elsewhere = (technique: string, about: string, most = 2): Occurrence[] =>
  acrossSubjects(occurrences(technique).filter((o) => o.how && o.about !== about && o.distance === 1 && o.subject.key !== subjectOf(about).key)).slice(0, most);

export interface Move {
  id: string;
  title: string;
  /** The theorems of the reading in whose proofs it is at work. */
  here: { about: string; title: string; how: string }[];
  there: Occurrence[];
}
/** The techniques at work in the proofs of a reading, those met most often first. */
export function movesIn(reading: string): Move[] {
  const dev = developments().get(reading);
  if (!dev) return [];
  const known = new Set(shared());
  const here = new Map<string, Move["here"]>();
  for (const id of dev.shows) {
    const a = loadAtom(id);
    // A reading may show a proof by itself, or a statement with its proofs behind it.
    const proofs = a?.proves ? [id] : incoming(id).proofs;
    for (const p of proofs) {
      const about = loadAtom(p)?.proves;
      if (!about || !hasAtom(about)) continue;
      for (const t of loadAtom(p)?.techniques ?? []) {
        if (!known.has(t?.atom) || !isSentence(t.citation ?? "")) continue;
        const l = here.get(t.atom) ?? [];
        if (!l.some((x) => x.about === about)) l.push({ about, title: labelHtml(about), how: short(t.citation!) });
        here.set(t.atom, l);
      }
    }
  }
  return [...here]
    .map(([id, l]) => ({ id, title: labelHtml(id), here: l, there: elsewhere(id, l[0].about, 1).filter((o) => !dev.shows.includes(o.about)) }))
    .sort((x, y) => y.here.length - x.here.length || x.id.localeCompare(y.id));
}

/** A theorem to look at before its proof, with four things that one may have noticed. */
export interface Exercise {
  about: string;
  title: string;
  html: string;
  subject: string;
  /** The technique for whose sake it was taken. */
  technique: string;
  options: {
    technique: string;
    name: string;
    cue: string;
    /** The proofs of this theorem that do it. */
    used: { proof: string; title: string; how: string }[];
    /** Where no proof does it: how it differs from one that is used. */
    unlike: string;
  }[];
}

const LONGEST = 420;
/**
 * The first theorems of the practice, chosen by hand: whoever comes for the first time should know every word in them.
 * The others follow in the order of chance.
 */
export const FIRST = [
  "nt.primes.infinite", "comb.count.handshake", "nt.approx.root-two", "ana.series.telescoping", "comb.count.even-odd", "geo.plane.lattice-triangle",
  "comb.ramsey.subset-sum", "nt.approx.root-n", "ana.cont.intermediate", "comb.graphs.eulerian", "ana.series.harmonic", "grp.foundations.even-order-has-involution",
  "ana.ineq.exponential-tangent", "comb.graphs.bipartite", "lin.maps.agreement", "nt.squares.not-three", "ana.line.monotone", "ring.noncomm.unit-one-minus",
];
export const IN_A_SET = 6;
let made: Exercise[][] | undefined;
/** The exercises, in sets of six. Always the same ones for the same library, so that a page can be made of each. */
export function exerciseSets(): Exercise[][] {
  if (made) return made;
  const known = new Set(shared());
  const taught = new Set([...developments().values()].flatMap((d) => d.shows));
  // For each technique, the theorems that a reading shows and that say what they mean without much before them.
  const model = new Map<string, string[]>();
  const uses = new Map<string, Map<string, Exercise["options"][number]["used"]>>();
  for (const t of known)
    for (const o of occurrences(t)) {
      if (!taught.has(o.about) || o.distance > 2 || !o.how) continue;
      const a = loadAtom(o.about)!;
      if (a.kind !== "statement" || !a.title || a.body.length > LONGEST || a.body.includes("[[") || /^\([a-c]\)/m.test(a.body)) continue;
      model.set(t, [...(model.get(t) ?? []), o.about]);
    }
  for (const about of new Set([...model.values()].flat())) {
    const m = new Map<string, Exercise["options"][number]["used"]>();
    for (const p of incoming(about).proofs)
      for (const t of loadAtom(p)?.techniques ?? [])
        if (known.has(t?.atom)) m.set(t.atom, [...(m.get(t.atom) ?? []), { proof: p, title: isUntitled(p) ? "" : labelHtml(p), how: isSentence(t.citation ?? "") ? short(t.citation!) : "" }]);
    uses.set(about, m);
  }
  const list: Known[] = [...known].map((id) => ({ id, near: (loadAtom(id)?.details?.near ?? []).filter((n) => known.has(n)) }));
  const place = new Map(FIRST.map((id, i) => [id, i]));
  const pairs = choices(list, model, uses).sort((a, b) => (place.get(a.about) ?? FIRST.length) - (place.get(b.about) ?? FIRST.length));
  const exercises = pairs.map(({ about, technique, options }): Exercise => {
    const used = uses.get(about)!;
    const why = loadAtom(technique)?.relations ?? [];
    return {
      about,
      title: plainTitle(about),
      html: bodyUnderTitle(about),
      subject: subjectOf(about).title,
      technique,
      options: shuffled(options, about).map((t) => ({
        technique: t,
        name: labelHtml(t),
        cue: cueOf(t),
        used: used.get(t) ?? [],
        unlike: used.has(t) ? "" : said(why.find((r) => r?.target === t && r.relation === "confusable-with")?.reason ?? ""),
      })),
    };
  });
  const sets: Exercise[][] = [];
  for (let i = 0; i + IN_A_SET <= exercises.length; i += IN_A_SET) sets.push(exercises.slice(i, i + IN_A_SET));
  return (made = sets);
}
