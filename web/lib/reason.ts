import type { Across } from "./inquiries";

/** Why two trees are joined there, as Markdown: what the overview says, and the atoms that pass along the root. */
export function reasonOf(l: Across): string {
  const atoms = l.atoms.map((a) => `[[${a}]]`).join("; ");
  return [l.reason, atoms && `${l.kind === "need" ? "It takes" : "It refers to"}: ${atoms}.`].filter(Boolean).join(" ");
}
