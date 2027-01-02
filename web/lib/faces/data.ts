// The shapes of public/faces/*.json, which `npm run build` makes from the library (scripts/faces.mjs).

/** What a card says of an entry. */
export interface Entry {
  id: string;
  kind: string;
  title: string;
  gist: string;
}
/** A subject (0), a family (1), or the title of an entry. */
export type FilmRow = [0 | 1, string] | string;
export interface FilmData {
  rows: FilmRow[];
  /** The rest about the entries lies in files of this many, `film-0.json` and on, each fetched when one of its titles is opened. */
  each: number;
}
export type FilmPart = [id: string, kind: string, gist: string][];

export interface Rest extends Entry {
  /** How deep it lies: the length of the longest way down to it. */
  layer: number;
  /** What it rests on directly, as places in the same list. */
  on: number[];
}
export type DescentData = Rest[][];
export interface Plate {
  reading: string;
  title: string;
  box: string;
  svg: string;
}
export interface Formula {
  id: string;
  title: string;
  html: string;
}
export interface FalseClaim {
  id: string;
  html: string;
  why: string;
}
/** A number, and entries whose titles speak of it. */
export interface Counted {
  n: number;
  of: { id: string; title: string }[];
}
export interface Line {
  theorem: { id: string; title: string };
  proof: { id: string; title: string };
  html: string;
}
export type Question = [id: string, title: string, kind: string, gist: string];
export type Stripes = { title: string; families: { name: string; title: string; many: number }[] }[];
export interface Hinge {
  /** The words that are offered. */
  words: string[];
  titles: [id: string, title: string][];
}
/** A sign of mathematics, the font of KaTeX that has it, how it is said, how many entries use it, and some of them. */
export interface Sign {
  sign: string;
  font: "Main" | "Math" | "AMS" | "Size1" | "Size2";
  name: string;
  many: number;
  of: [id: string, title: string][];
}
