// The shapes of public/faces/*.json, which `npm run build` makes from the library (scripts/faces.mjs).

/** What a card says of an entry. */
export interface Entry {
  id: string;
  kind: string;
  title: string;
  gist: string;
}
/** A subject (0), a family (1), the title of an entry, or one that states something false (2). */
export type FilmRow = [0 | 1 | 2, string] | string;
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
