// The pages and pictures that have a paper and inks of their own, and what the night does to each: design/lights.css.
// "dark": the paper is dark already. "turns": light and dark change places. Else it lies in the moonlight as it is,
// because its words or its picture say "black", "white" or "dark", or because it shows a place, a thing or a photograph.
const DARK = new Set([
  ...["waves", "primes", "bells", "squares", "roots", "lists", "linear"].map(
    (t) => `treatise/${t}`,
  ),
  // At night it has a dark paper of its own: components/faces/hinge.css.
  "face/hinge",
  ...["throws-light-on", "is-proved-by"].map((v) => `view/${v}`),
  ...["lamps", "pair", "midnight", "fifths"].flatMap((d) => [
    `day/${d}`,
    `story/${d}`,
  ]),
]);
const TURNS = new Set([
  ...["loops", "table", "lens", "game", "groups"].map((t) => `treatise/${t}`),
  ...["rests-on", "is-a-case-of", "is-made-of"].map((v) => `view/${v}`),
  ...[
    "whole",
    "isle",
    "seventh",
    "wager",
    "solid",
    "names",
    "chomp",
    "boxes",
    "nails",
  ].map((d) => `story/${d}`),
]);

/** The classes of such a page. */
export const sheet = (
  kind: "treatise" | "view" | "day" | "story" | "face",
  name: string,
) => {
  const of = `${kind}/${name}`;
  return `light-day light-sheet${DARK.has(of) ? " light-dark" : TURNS.has(of) ? " light-turns" : ""}`;
};
