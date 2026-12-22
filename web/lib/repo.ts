// The repository as data: atoms by id, and what points at them.
import { readFileSync, readdirSync, existsSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";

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
  proves?: string;
  refutes?: string;
  solves?: string;
  requires?: { atom: string; capability?: string; reason?: string }[];
  relations?: { relation: string; target: string; reason?: string }[];
  lean?: LeanRecord;
  details?: { name?: string };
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
  paths?: Map<string, string>;
  atoms: Map<string, Atom | null>;
  links?: Links;
}

// Kept on globalThis so that a development server does not read the library again at every edit.
const g = globalThis as typeof globalThis & { __arche?: Store };
const store: Store = (g.__arche ??= { atoms: new Map() });

const ATOMS = path.join(ROOT, "library", "atoms");

export function atomPaths(): Map<string, string> {
  if (!store.paths) {
    store.paths = new Map();
    for (const cluster of readdirSync(ATOMS, { withFileTypes: true })) {
      if (!cluster.isDirectory()) continue;
      for (const f of readdirSync(path.join(ATOMS, cluster.name))) {
        if (f.endsWith(".yaml")) store.paths.set(f.slice(0, -5), path.join(ATOMS, cluster.name, f));
      }
    }
  }
  return store.paths;
}

export const hasAtom = (id: string) => atomPaths().has(id);

/** One atom, or null when the catalogue has none by that name or the file cannot be read. */
export function loadAtom(id: string): Atom | null {
  const known = store.atoms.get(id);
  if (known !== undefined) return known;
  const file = atomPaths().get(id);
  let atom: Atom | null = null;
  if (file) {
    try {
      const raw = parse(readFileSync(file, "utf8")) as Partial<Atom> | null;
      if (raw && typeof raw === "object") {
        atom = { ...raw, id, kind: raw.kind ?? "atom", cluster: raw.cluster ?? "", status: raw.status ?? "draft", body: raw.body ?? "" };
      }
    } catch (e) {
      console.warn(`atom ${id} could not be read:`, (e as Error).message);
    }
  }
  store.atoms.set(id, atom);
  return atom;
}

/** Atoms that point at an atom, by the way they point at it. */
export interface Incoming {
  proofs: string[];
  witnesses: string[];
  solutions: string[];
  examples: string[];
  falseClaims: string[];
  problems: string[];
}

type Links = Map<string, Incoming>;

const REF = /^(?:- |\s+- |\s+)(?:atom|target): ['"]?([\w.\-]+)['"]?\s*$/;

/**
 * Reads every file once, by line and not as YAML: 21,000 full parses take most of a minute and
 * this takes about a second. It looks only at top-level keys and at `atom:` and `target:` lines.
 */
function scanLinks(): Links {
  const links: Links = new Map();
  const at = (id: string) => {
    let x = links.get(id);
    if (!x) links.set(id, (x = { proofs: [], witnesses: [], solutions: [], examples: [], falseClaims: [], problems: [] }));
    return x;
  };
  for (const [id, file] of atomPaths()) {
    let section = "";
    let kind = "";
    const single: Record<string, string> = {};
    const targets = new Set<string>();
    for (const line of readFileSync(file, "utf8").split("\n")) {
      const top = /^([a-z_]+):\s*(.*)$/.exec(line);
      if (top) {
        section = top[1];
        if (section === "kind") kind = top[2].trim();
        else if (section === "proves" || section === "refutes" || section === "solves") single[section] = top[2].trim().replace(/^['"]|['"]$/g, "");
      } else if (section === "requires" || section === "relations" || section === "exercises") {
        const m = REF.exec(line);
        if (m) targets.add(m[1]);
      }
    }
    if (single.proves) at(single.proves).proofs.push(id);
    if (single.refutes) at(single.refutes).witnesses.push(id);
    if (single.solves) at(single.solves).solutions.push(id);
    const list = kind === "example" ? "examples" : kind === "refuted-claim" ? "falseClaims" : kind === "problem" ? "problems" : null;
    if (list) for (const t of targets) at(t)[list].push(id);
  }
  for (const x of links.values()) for (const l of Object.values(x) as string[][]) l.sort();
  return links;
}

export function incoming(id: string): Incoming {
  store.links ??= scanLinks();
  return store.links.get(id) ?? { proofs: [], witnesses: [], solutions: [], examples: [], falseClaims: [], problems: [] };
}

export function readText(...parts: string[]): string {
  return readFileSync(path.join(ROOT, ...parts), "utf8");
}
export function listDir(...parts: string[]): string[] {
  const d = path.join(ROOT, ...parts);
  return existsSync(d) ? readdirSync(d).sort() : [];
}
