// The repository as data: atoms by id, and what points at them.
import { existsSync, mkdirSync, openSync, readFileSync, readSync, readdirSync, writeFileSync } from "node:fs";
import path from "node:path";
import { deflateRawSync, inflateRawSync } from "node:zlib";
import { parse } from "yaml";
import { onSite } from "./subjectKeys.ts";
import { practised, type Facts } from "./practises.ts";

/** The checkout this app stands in. Set ARCHE_ROOT when `web/` is run from elsewhere. */
export const ROOT = process.env.ARCHE_ROOT ?? path.join(/*turbopackIgnore: true*/ process.cwd(), "..");

export interface LeanRecord {
  path?: string;
  declaration?: string;
  scope?: string;
  status?: string;
  reason?: string;
}

export interface Atom {
  id: string;
  kind: string;
  cluster: string;
  status: string;
  body: string;
  title?: string;
  gist?: string;
  parts?: { id: string; title?: string; reason?: string }[];
  techniques?: { atom: string; citation?: string; span?: "whole" | string[]; distance?: number }[];
  /** Of a technique: the smaller ones that it is made of. */
  components?: string[];
  references?: string[];
  exercises?: unknown;
  steps?: { id: string; output?: string; after?: string[] }[];
  hypotheses?: { hypothesis: string; used_in?: string[] }[];
  task?: { level?: number; form?: string };
  source_proof_group?: string[];
  proves?: string;
  refutes?: string;
  solves?: string;
  requires?: { atom: string; capability?: string; reason?: string }[];
  relations?: { relation: string; target: string; reason?: string }[];
  lean?: LeanRecord;
  source?: { path?: string; first?: number };
  details?: { name?: string; cue?: string; near?: string[] };
}

export const KIND: Record<string, string> = {
  definition: "Definition",
  statement: "Statement",
  proof: "Proof",
  example: "Example",
  "refuted-claim": "A false claim",
  witness: "Witness",
  comparison: "Comparison",
  technique: "Technique",
  problem: "Problem",
  solution: "Solution",
  explanation: "Explanation",
};

export const kindName = (k: string) => KIND[k] ?? k.charAt(0).toUpperCase() + k.slice(1).replaceAll("-", " ");

interface Store {
  titled?: { id: string; kind: string; title: string }[];
  paths?: Map<string, string>;
  families?: Map<string, string[]>;
  atoms: Map<string, Atom | null>;
  /** While the pack is written: every file as it was read, since more than one step needs it. */
  raw?: Map<string, Partial<Atom> | null>;
  links?: Links;
  pack?: Pack | null;
}

// Kept on globalThis so that a development server does not read the library again at every edit.
const g = globalThis as typeof globalThis & { __arche?: Store };
const store: Store = (g.__arche ??= { atoms: new Map() });

const ATOMS = path.join(ROOT, "library", "atoms");

/**
 * The catalogue in two files, for a server that has no `library/atoms`: the texts of all atoms one
 * after another, and an index with the place of each and what the scan of the links finds.
 * On Vercel a function would otherwise have to carry and read some 30,000 files, and may weigh 250 MB:
 * so each text is packed small by itself, and may assume the words of some atoms at the beginning of the file.
 */
const ASSUMED = 32768;
export const PACK = path.join(/*turbopackIgnore: true*/ process.cwd(), ".pack");
interface Pack {
  file: number;
  assumed: Buffer;
  places: Map<string, [from: number, length: number]>;
}
interface PackIndex {
  places: [id: string, from: number, length: number][];
  titled: NonNullable<Store["titled"]>;
  links: [string, Partial<Incoming>][];
}

/** Writes the pack. Run by `npm run build`, before the pages are made. */
export function writePack(): { atoms: number; bytes: number } {
  const places: PackIndex["places"] = [];
  const files = [...atomPaths()];
  // Some atoms from all over the library, so that every kind and subject lends its usual words.
  const dictionary = Buffer.concat(files.filter((_, i) => i % Math.ceil(files.length / 24) === 0).map(([id]) => Buffer.from(JSON.stringify(rawAtom(id))).subarray(0, 2000))).subarray(0, ASSUMED);
  const assumed = Buffer.concat([dictionary, Buffer.alloc(ASSUMED - dictionary.length, " ")]);
  const texts: Buffer[] = [assumed];
  let from = ASSUMED;
  store.raw = new Map();
  for (const [id] of files) {
    // As JSON, which is read thirty times as fast as YAML: a page asks for a hundred atoms and more.
    const raw = rawAtom(id);
    store.raw.set(id, raw);
    const text = deflateRawSync(JSON.stringify(raw), { level: 9, dictionary: assumed });
    places.push([id, from, text.length]);
    texts.push(text);
    from += text.length;
  }
  const links = [...scanLinks()].map(([id, x]): PackIndex["links"][number] => [id, Object.fromEntries(Object.entries(x).filter(([, l]) => l.length))]);
  mkdirSync(PACK, { recursive: true });
  writeFileSync(path.join(PACK, "atoms.bin"), Buffer.concat(texts));
  writeFileSync(path.join(PACK, "index.json"), JSON.stringify({ places, titled: store.titled!, links } satisfies PackIndex));
  return { atoms: places.length, bytes: from };
}

/** The pack, if this server has no library beside it. The library itself always goes first, so an old pack is never read. */
function pack(): Pack | null {
  if (store.pack === undefined) {
    if (existsSync(ATOMS)) store.pack = null;
    else {
      const index = JSON.parse(readFileSync(path.join(PACK, "index.json"), "utf8")) as PackIndex;
      store.titled = index.titled;
      store.links = new Map(index.links.map(([id, x]) => [id, { ...none(), ...x }]));
      const file = openSync(path.join(PACK, "atoms.bin"), "r");
      const assumed = Buffer.alloc(ASSUMED);
      readSync(file, assumed, 0, ASSUMED, 0);
      store.pack = { file, assumed, places: new Map(index.places.map(([id, from, length]) => [id, [from, length]])) };
    }
  }
  return store.pack;
}

function atomText(id: string): string | null {
  const packed = pack();
  if (packed) {
    const place = packed.places.get(id);
    if (!place) return null;
    const text = Buffer.alloc(place[1]);
    readSync(packed.file, text, 0, place[1], place[0]);
    return inflateRawSync(text, { dictionary: packed.assumed }).toString("utf8");
  }
  const file = atomPaths().get(id);
  return file ? readFileSync(file, "utf8") : null;
}

/** What the file of an atom says, or null where nobody can read it. */
function rawAtom(id: string): Partial<Atom> | null {
  if (store.raw?.has(id)) return store.raw.get(id)!;
  const text = atomText(id);
  if (text === null) return null;
  try {
    const raw = (pack() ? JSON.parse(text) : parse(text)) as Partial<Atom> | null;
    return raw && typeof raw === "object" ? raw : null;
  } catch (e) {
    console.warn(`atom ${id} could not be read:`, (e as Error).message);
    return null;
  }
}

/** What `npm run build` worked out for a server that has no library beside it, or null where the library is. */
export function fromPack<T>(name: string): T | null {
  return pack() ? (JSON.parse(readFileSync(path.join(PACK, name), "utf8")) as T) : null;
}

/** Every atom as it is written (in the pack: as JSON), for whoever looks through all of them and not into one. */
export function* atomTexts(): Generator<[id: string, text: string]> {
  for (const id of (pack()?.places ?? atomPaths()).keys()) yield [id, atomText(id)!];
}

const HEAD = new Set(["kind", "cluster", "title", "gist", "body", "refutes", "details", "parts"]);
/**
 * What an atom says of itself, without what it says about others: the lists of links are most of a file, and
 * whoever reads all atoms would wait half a minute for them. It is not kept.
 */
export function atomHead(id: string): Pick<Atom, "kind" | "cluster" | "title" | "gist" | "body" | "refutes" | "details" | "parts"> | null {
  const whole = pack() || store.raw ? rawAtom(id) : undefined;
  if (whole === null) return null;
  if (whole) return { ...whole, kind: whole.kind ?? "atom", cluster: whole.cluster ?? "", body: whole.body ?? "" };
  const text = atomText(id);
  if (text === null) return null;
  const some = text.split(/^(?=[a-z_]+:)/m).filter((part) => HEAD.has(part.slice(0, part.indexOf(":"))));
  try {
    const raw = parse(some.join("")) as Partial<Atom>;
    return { ...raw, kind: raw.kind ?? "atom", cluster: raw.cluster ?? "", body: raw.body ?? "" };
  } catch {
    return null;
  }
}

function atomPaths(): Map<string, string> {
  if (!store.paths) {
    store.paths = new Map();
    for (const cluster of readdirSync(ATOMS, { withFileTypes: true })) {
      if (!cluster.isDirectory() || !onSite(cluster.name)) continue;
      for (const f of readdirSync(path.join(ATOMS, cluster.name))) {
        if (f.endsWith(".yaml")) store.paths.set(f.slice(0, -5), path.join(ATOMS, cluster.name, f));
      }
    }
  }
  return store.paths;
}

/** The atoms of each cluster. Only where the library itself is. */
export function familyIds(): Map<string, string[]> {
  if (store.families) return store.families;
  const out = (store.families = new Map<string, string[]>());
  for (const [id, file] of atomPaths()) {
    const cluster = path.basename(path.dirname(file));
    const list = out.get(cluster);
    if (list) list.push(id);
    else out.set(cluster, [id]);
  }
  return out;
}

export const hasAtom = (id: string) => (pack()?.places ?? atomPaths()).has(id);

const readings = new Map<string, boolean>();
/** Whether a reading is in this checkout. */
export function hasReading(id: string): boolean {
  if (!readings.has(id)) readings.set(id, onSite(id) && existsSync(path.join(ROOT, "library", "developments", `${id}.md`)));
  return readings.get(id)!;
}

const LESSON = /^lessons\/(?:techniques|groups\/([\w-]+))\/(?:\d+-)?([\w-]+)\.md$/;
/** What the text already says about where the exercise is stays as it is: a link beside it, or another lesson. */
const ELSEWHERE = /^(?:\s?\([a-z]\))?,?\s+(?:\(\[\[x\.|of (?:the|lesson|that)\b|in (?:the )?lesson\b)/;
/**
 * Atoms cut out of a lesson still say "Exercise 17", which is an atom too, named after the lesson and the number.
 * The words become a link to it. "Exercise 17 of [[lesson.…]]" is an exercise of that other lesson.
 */
export function linkExercises(body: string, source?: string): string {
  const [, family, name] = LESSON.exec(source ?? "") ?? [];
  const here = name && (family ? `grp.${family === "homomorphisms" ? "homs" : family}.${name}` : `tech.${name}`);
  const link = (n: string, words: string, lesson = here) => (lesson && hasAtom(`x.${lesson}.${n.padStart(2, "0")}`) ? `[[x.${lesson}.${n.padStart(2, "0")}|${words}]]` : words);
  return body
    .replace(/\[\[[^\]]*\]\]|\bExercise\s+(\d+)(?![\d.]*\d)(?:((?:\s?\([a-z]\))?) of \[\[lesson\.([\w.-]+)\]\])?/g, (whole, n?: string, part?: string, other?: string, at?: number) => {
      if (!n || (!other && ELSEWHERE.test(body.slice(at! + whole.length)))) return whole;
      const made = link(n, `Exercise ${n}`, other);
      return made.startsWith("[[") ? made + (part ?? "") : whole;
    })
    .replace(/\bExercises\s+(\d+(?:, \d+)*,? and \d+)\b(?!\s+of\b)/g, (_, all: string) => `Exercises ${all.replace(/\d+/g, (n) => link(n, n))}`);
}

/** One atom, or null when the catalogue has none by that name or the file cannot be read. */
export function loadAtom(id: string): Atom | null {
  const known = store.atoms.get(id);
  if (known !== undefined) return known;
  const raw = rawAtom(id);
  const atom: Atom | null = raw && { ...raw, id, kind: raw.kind ?? "atom", cluster: raw.cluster ?? "", status: raw.status ?? "draft", body: linkExercises(raw.body ?? "", raw.source?.path) };
  store.atoms.set(id, atom);
  return atom;
}

/** The statement a proof, solution or witness belongs to; anything else is itself. */
export function home(id: string): string | null {
  let a = loadAtom(id);
  for (let steps = 0; a && steps < 5; steps++) {
    const of: string | undefined = a.kind === "proof" ? a.proves : a.kind === "solution" ? a.solves : a.kind === "witness" ? a.refutes : undefined;
    if (!of || !hasAtom(of)) break;
    a = loadAtom(of);
  }
  return a?.id ?? null;
}

/** Atoms that point at an atom, by the way they point at it. */
export interface Incoming {
  proofs: string[];
  witnesses: string[];
  solutions: string[];
  examples: string[];
  falseClaims: string[];
  problems: string[];
  /** For a problem: at most two theorems or techniques that it trains, the first the most. See lib/practises.ts. */
  practises: string[];
  /** Atoms of any kind that name this one among what they require. */
  usedBy: string[];
  /** Atoms that name this one in a relation. Which relation and why is in the atom that says it. */
  relatedBy: string[];
  comparisons: string[];
  /** The proofs and solutions in which this technique is at work. */
  atWork: string[];
  /** The techniques of which this one is a part. */
  partOf: string[];
}

type Links = Map<string, Incoming>;
const none = (): Incoming => ({ proofs: [], witnesses: [], solutions: [], examples: [], falseClaims: [], problems: [], practises: [], usedBy: [], relatedBy: [], comparisons: [], atWork: [], partOf: [] });

const REF = /^(?:- |\s+- |\s+)(?:atom|target): ['"]?([\w.\-]+)['"]?\s*$/;

/** Of the entries that one entry requires, those on which none of the others rests. */
export function furthest(of: ReadonlySet<string>, needs: ReadonlyMap<string, ReadonlySet<string>>): string[] {
  const under = new Set<string>();
  for (const t of of) {
    const seen = new Set<string>([t]); // t itself stays, even if it stood on a circle
    const next = [t];
    for (let x = next.pop(); x; x = next.pop())
      for (const y of needs.get(x) ?? []) if (!seen.has(y)) (seen.add(y), under.add(y), next.push(y));
  }
  const far = [...of].filter((t) => !under.has(t));
  return far.length ? far : [...of]; // on a circle each would hide the other
}

/**
 * Reads every file once, by line and not as YAML: 21,000 full parses take most of a minute and
 * this takes about a second. It looks only at top-level keys and at `atom:` and `target:` lines.
 */
function scanLinks(): Links {
  const links: Links = new Map();
  const titles: NonNullable<Store["titled"]> = [];
  const needs = new Map<string, Set<string>>();
  const shown: { id: string; list: "examples" | "falseClaims" | "problems" }[] = [];
  const facts: Facts = { atoms: new Map(), needed: new Map() };
  const at = (id: string) => {
    let x = links.get(id);
    if (!x) links.set(id, (x = none()));
    return x;
  };
  for (const [id, file] of atomPaths()) {
    let section = "";
    let kind = "";
    let cluster = "";
    let named = false;
    let last = "";
    const uses = new Map<string, string>();
    const single: Record<string, string> = {};
    const targets = new Set<string>();
    const requires = new Set<string>();
    const relates = new Set<string>();
    const compares: string[] = [];
    const moves = new Set<string>();
    const pieces = new Set<string>();
    const mentions = new Set<string>();
    for (const line of readFileSync(file, "utf8").split("\n")) {
      const top = /^([a-z_]+):\s*(.*)$/.exec(line);
      if (top) {
        section = top[1];
        if (section === "kind") kind = top[2].trim();
        else if (section === "cluster") cluster = top[2].trim();
        else if (section === "body" && /^['"]?\*\*/.test(top[2])) named = true;
        else if (section === "title" && top[2]) (named = true), titles.push({ id, kind, title: top[2].trim().replace(/^(['"])(.*)\1$/, "$2").replaceAll("''", "'") });
        else if (section === "proves" || section === "refutes" || section === "solves") single[section] = top[2].trim().replace(/^['"]|['"]$/g, "");
      } else if (section === "requires" || section === "relations" || section === "exercises") {
        const m = REF.exec(line);
        if (m) {
          if (section === "requires") requires.add((last = m[1])), uses.set(last, "");
          else targets.add(m[1]);
          if (section === "relations") relates.add(m[1]);
        } else if (section === "requires") {
          const c = /^\s+capability: (\w+)/.exec(line);
          if (c) uses.set(last, c[1]);
        }
      } else if (section === "body") {
        // Older entries have their name in bold at the beginning.
        if (!named && last !== "body" && line.trim()) (last = "body"), (named = /^\s*\*\*/.test(line));
      } else if (section === "techniques") {
        const m = REF.exec(line);
        if (m) moves.add(m[1]);
      } else if (section === "components" && kind === "technique") {
        const m = /^\s*- ([\w.\-]+)\s*$/.exec(line);
        if (m) pieces.add(m[1]);
      } else if (section === "compares" || section === "source_proof_group") {
        const m = /^\s*- ([\w.\-]+)\s*$/.exec(line);
        if (m) compares.push(m[1]);
      } else if (section === "references" && (kind === "problem" || kind === "solution")) {
        const m = /^\s*- ([\w.\-]+)\s*$/.exec(line);
        if (m) mentions.add(m[1]);
      }
    }
    needs.set(id, requires);
    facts.atoms.set(id, { kind, cluster, named, uses, solves: single.solves });
    for (const t of requires) facts.needed.set(t, (facts.needed.get(t) ?? 0) + 1);
    for (const t of requires) at(t).usedBy.push(id);
    for (const t of relates) at(t).relatedBy.push(id);
    for (const t of moves) at(t).atWork.push(id);
    for (const t of pieces) at(t).partOf.push(id);
    for (const t of compares) at(t).comparisons.push(id);
    if (single.proves) at(single.proves).proofs.push(id);
    if (single.refutes) at(single.refutes).witnesses.push(id);
    if (single.solves) at(single.solves).solutions.push(id);
    // A problem is about what it names, and about what its solution calls on.
    if (kind === "problem") for (const t of mentions) targets.add(t);
    if (kind === "solution" && single.solves) for (const t of mentions) if (!at(t).problems.includes(single.solves)) at(t).problems.push(single.solves);
    const list = kind === "example" ? "examples" : kind === "refuted-claim" ? "falseClaims" : kind === "problem" ? "problems" : null;
    if (list) {
      for (const t of targets) if (!at(t)[list].includes(id)) at(t)[list].push(id);
      shown.push({ id, list });
    }
  }
  // An example needs the definition of a group, but it does not belong on the page of a group for that.
  for (const { id, list } of shown) for (const t of furthest(needs.get(id)!, needs)) if (!at(t)[list].includes(id)) at(t)[list].push(id);
  // A basic page that would be left with none gets a few that require it directly, first those that require little else.
  const bare = { examples: new Set<string>(), falseClaims: new Set<string>(), problems: new Set<string>() };
  for (const { id, list } of shown) for (const t of needs.get(id)!) if (!at(t)[list].length) bare[list].add(t);
  for (const { id, list } of shown.sort((a, b) => needs.get(a.id)!.size - needs.get(b.id)!.size || (a.id < b.id ? -1 : 1)))
    for (const t of needs.get(id)!) if (bare[list].has(t) && at(t)[list].length < 8) at(t)[list].push(id);
  for (const [p, trained] of practised(facts)) {
    at(p).practises.push(...trained);
    for (const t of trained) if (!at(t).problems.includes(p)) at(t).problems.push(p);
  }
  store.titled = titles;
  for (const x of links.values()) for (const [k, l] of Object.entries(x) as [string, string[]][]) if (k !== "practises") l.sort();
  return links;
}

export function incoming(id: string): Incoming {
  pack();
  store.links ??= scanLinks();
  return store.links.get(id) ?? none();
}

/** Every atom that has a title. */
export function titled() {
  pack();
  store.links ??= scanLinks();
  return store.titled!;
}

export function readText(...parts: string[]): string {
  return readFileSync(path.join(ROOT, ...parts), "utf8");
}
export function listDir(...parts: string[]): string[] {
  const d = path.join(ROOT, ...parts);
  return existsSync(d) ? readdirSync(d).sort() : [];
}
