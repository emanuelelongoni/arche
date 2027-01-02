// What is missing before a text that is online can be called verified. verify.py reads the facts; the words are here.
//
// A matter is something that no record says by itself: a decision, a preprint, a review that was stopped. Claude writes it
// (`matters` in the store), and the editor settles it.

const many = (x, one, more = `${one}s`) => `${x.toLocaleString("en-GB")} ${x === 1 ? one : more}`;

/** The kinds of gaps, the most urgent first: a name for the filter, what it means, and the words for one text. */
export const KINDS = {
  matter: ["Needs your eye", "Something that no record settles: a decision, a preprint, a review that was stopped.", (r) => many(r.matters.length, "matter to settle", "matters to settle")],
  known: ["Known faults online", "Astra found faults in the wording that is online.", () => "Astra found faults in this wording"],
  never: ["Never reviewed", "No review by Astra is on record. This includes texts that were read before records began.", () => "No review by Astra on record"],
  talk: ["Second look missing", "Claude has corrected what Astra found, and Astra has not seen the corrections.", () => "Astra has not seen the corrections"],
  older: ["Changed since its review", "Astra read an earlier wording.", () => "Only an earlier wording was reviewed"],
  open: ["Claims without a proof", "Claims of the text itself that Lean has not certified.", (r) => `${many(r.open, "claim")} without a proof in Lean`],
  drills: ["Exercises without a proof", "Answers to exercises that Lean has not certified.", (r) => `${many(r.drills, "exercise")} without a proof in Lean`],
  nolist: ["Claims never listed", "Nobody has listed which claims of the text need a proof.", () => "Its claims were never listed"],
  bare: ["Rests on unproved entries", "The text uses entries of the library that Lean has not certified.", (r) => `${many(r.bare.length, "library entry", "library entries")} without a proof in Lean`],
  trust: ["Taken on trust", "The text says itself that it takes something on trust.", (r) => `${many(r.trust.length, "place")} on trust`],
  papers: ["Cites new papers", "It cites papers of 2025 or 2026 whose mathematics nobody here has checked.", (r) => many(r.papers.length, "recent paper")],
};

const LACKS = (r) => ({ matter: r.matters?.length, open: r.open, drills: r.drills, nolist: r.nolist, bare: r.bare.length, trust: r.trust.length, papers: r.papers.length });

/** The kinds that one text has, in the order of KINDS. */
export const gaps = (row) => { const lacks = LACKS(row); return Object.keys(KINDS).filter((k) => (k === row.astra ? true : lacks[k])); };

/** What decides which text comes first. */
const weight = (r) => (r.matters.length ? 1e6 : 0) + ({ known: 8e4, never: 4e4, talk: 2e4, older: 1e4 }[r.astra] ?? 0) + (r.trust.length ? 5e3 : 0) + (r.papers.length ? 3e3 : 0) + 100 * r.open + 10 * r.bare.length + r.drills;

/** One state for each text, for the picture of the whole. */
export const state = (row, found = gaps(row)) => (!found.length ? "clear" : row.astra === "known" ? "known" : row.astra === "never" ? "never" : row.astra === "settled" ? "proofs" : "again");

/**
 * The register as the desk shows it: each text with its gaps in words, those that the next release closes (`mends`), and
 * what the editor said about it. `kept` is what stands in the store.
 */
export function register(found, kept) {
  const about = new Map();
  const elsewhere = new Set(); // reviews whose faults are in something that is not online
  for (const [name, m] of Object.entries(kept.matters ?? {})) for (const id of m.texts ?? []) {
    if (m.elsewhere && m.reviews?.[id]) elsewhere.add(`${id} ${m.reviews[id]}`); // a later review counts again
    const wish = kept.wishes?.[`matter.${name}`];
    if (m.say && !(wish?.wish === "settled" && wish.about === m.say)) about.set(id, [...(about.get(id) ?? []), { name, say: m.say }]);
  }
  const judged = (row, id, own) => ({ ...row, matters: about.get(id) ?? [], astra: row.astra === "known" && elsewhere.has(`${id} ${row.said ?? own}`) ? "settled" : row.astra });
  const texts = found.texts.map(({ then, ...own }) => {
    const row = judged(own, own.id), has = gaps(row), left = then ? gaps(judged({ ...then }, own.id, own.said)) : has;
    return { ...row, gaps: has, words: has.map((k) => KINDS[k][2](row)), state: state(row, has), mends: has.filter((k) => !left.includes(k)), left: left.length, wish: kept.wishes?.[own.id]?.wish === "first" ? kept.wishes[own.id] : null };
  }).sort((a, b) => weight(b) - weight(a) || a.title.localeCompare(b.title));
  return { ...found, texts };
}

/** The numbers of one day, for the line that shows how the work goes on. */
export function numbers({ texts, entries }) {
  const all = Object.fromEntries(["clear", "proofs", "again", "never", "known"].map((s) => [s, texts.filter((t) => t.state === s).length]));
  return { texts: texts.length, ...all, entries: entries.length };
}

/** The history with today's numbers: one row for each day, the last count of the day. */
export const dated = (history, today, day) => [...history.filter((h) => h.day !== day), { day, ...today }].slice(-400);
