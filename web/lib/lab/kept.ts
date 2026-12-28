// What a reader wrote in a lab: what they expected, saw and measured. It stays in this browser, each reader's by itself.
import { drawer, reader, type Reader } from "../study/reader.ts";
import type { Reading } from "./book.ts";

const LABS = "arche-labs";
export type Way = "steady" | "over";
export interface BookNotes {
  expect: Partial<Record<string, Way>>;
  saw: Partial<Record<string, Way>>;
  readings: Reading[];
  said: number | null;
}
export const NOTHING: BookNotes = { expect: {}, saw: {}, readings: [], said: null };

export const labsAt = (r: Reader | null = reader) => drawer(LABS, r);
export function bookNotes(): BookNotes {
  try {
    const all = JSON.parse(localStorage.getItem(labsAt()) ?? "{}") as { book?: BookNotes };
    if (Array.isArray(all.book?.readings)) return { ...NOTHING, ...all.book };
  } catch {
    // A private window, or something unreadable: begin anew.
  }
  return NOTHING;
}
export function keepBook(book: BookNotes) {
  try {
    localStorage.setItem(labsAt(), JSON.stringify({ book }));
  } catch {
    // Nothing can be kept here; the bench works all the same.
  }
}
