// Notes that are reached by fifths. Heights are measured in cents: an octave has 1200, a semitone of a piano 100.
export const FIFTH = 1200 * Math.log2(3 / 2);
/** By how much twelve pure fifths are more than seven octaves. */
export const COMMA = 12 * FIFTH - 8400;
/** The height of the n-th note, when a share of the comma is taken from the twelve fifths, a twelfth from each. */
export const height = (n: number, share = 0) => n * (FIFTH - (share * COMMA) / 12);
/** The same note within the first octave, from 0 up to 1200. */
export const within = (cents: number) => ((cents % 1200) + 1200) % 1200;
export const NAMES = ["C", "G", "D", "A", "E", "B", "F♯", "C♯", "G♯", "D♯", "A♯", "E♯", "B♯"];
/** The C in the middle of a piano, in vibrations a second. */
export const C = 261.63;
export const frequency = (cents: number) => C * 2 ** (cents / 1200);
/** How far n pure fifths are from the nearest whole number of octaves, above it or below it. */
export const miss = (n: number) => n * FIFTH - 1200 * Math.round((n * FIFTH) / 1200);
