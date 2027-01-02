/** What the search gives, for the browser and the server. */
export interface Place {
  href: string;
  /** Its name as plain text. */
  title: string;
  kind: string;
}
export interface FoundPlace extends Place {
  /** Its name, and a line of what it says, as HTML. */
  name: string;
  says: string;
  /** Its family and subject. */
  where: string;
  /** What stands before the name of something that is not true. */
  lead?: string;
  /** What is claimed falsely, as HTML, where the name does not say it. */
  claim?: string;
  /** What stands before the claim: "Not true:", or that these are only its first words. */
  before?: string;
}
export interface Found {
  places: FoundPlace[];
  /** What was looked for in place of a word that the library does not know. */
  instead: { typed: string; taken: string }[];
}

/** What somebody can narrow a search to. */
export const KINDS: { key: string; name: string; kinds: ReadonlySet<string> }[] = [
  { key: "readings", name: "Readings", kinds: new Set(["reading", "reading to come", "inquiry"]) },
  { key: "books", name: "Longer works", kinds: new Set(["inquiry", "chapter", "treatise", "subject", "arc", "atlas"]) },
  { key: "statements", name: "Definitions and theorems", kinds: new Set(["definition", "statement", "object", "construction", "representation"]) },
  { key: "techniques", name: "Techniques", kinds: new Set(["technique"]) },
  { key: "examples", name: "Examples", kinds: new Set(["example", "refuted-claim", "witness"]) },
  { key: "proofs", name: "Proofs", kinds: new Set(["proof", "comparison"]) },
  { key: "exercises", name: "Exercises", kinds: new Set(["problem"]) },
];

export const planningRoute = (route = "") => route === "plan" || route.startsWith("plan-");

/** Addresses of the reference in Find your way, including older links. */
export const referenceRoute = (hash: string) => /^#(?:plan|(?:plan-)?(?:find|reference|(?:theme|themes|az)-[\w.-]+))$/.test(hash) ? hash.slice(1) : "";
