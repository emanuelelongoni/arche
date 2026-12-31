// Clocks as groups: hours are the numbers 0, …, n − 1.
import { gcd } from "../numbers.ts";

export const mod = (a: number, n: number) => ((a % n) + n) % n;
export const hours = (n: number) => Array.from({ length: n }, (_, i) => i);

/* What becomes of 1 on some clocks. */
export const CLOCKS = [2, 3, 4, 6, 8, 12];
/** A least common multiple of the clocks. */
export const ALL = 24;
export type Clash = { from: number; to: number };
/** The maps that take remainders and that a choice of values does not respect. */
export const clashes = (r: number[]): Clash[] =>
  CLOCKS.flatMap((m, i) => CLOCKS.flatMap((n, j) => (n < m && m % n === 0 && mod(r[i], n) !== r[j] ? [{ from: m, to: n }] : [])));
/** The least number from 0 on that does the same as the choice, or −1. */
export const same = (r: number[]) => hours(ALL).findIndex((x) => CLOCKS.every((n, i) => mod(x, n) === r[i]));

/* Endless sums on the clocks with 1!, 2!, 3!, … hours. */
export const factorial = (m: number): number => (m ? m * factorial(m - 1) : 1);
/** 0! + 1! + 2! + … or 1 · 1! + 2 · 2! + …, stopped before m!, on the clock with m! hours. */
export const stopped = (m: number, own: boolean) => mod(hours(m).reduce((s, k) => s + (own ? k : 1) * factorial(k), 0), factorial(m));
/** The first m up to `last` for which the integer does not do what the sum does on the clock with m! hours, or 0. */
export const refuted = (x: number, own: boolean, last: number) => hours(last).findIndex((i) => mod(x, factorial(i + 1)) !== stopped(i + 1, own)) + 1;

/* What is lost when a clock is multiplied. */
/** All pairs of a lost hour x on the clock with n hours and its culprit k on the clock with m hours: mx = nk. */
export const lost = (m: number, n: number) => hours(gcd(m, n)).map((j) => ({ x: (j * n) / gcd(m, n), k: (j * m) / gcd(m, n) }));

/* Room for a quarter turn. */
/** The hours whose square is −1. */
export const turns = (n: number) => hours(n).filter((c) => mod(c * c + 1, n) === 0);
export type Place = [number, number];
/** On which of the lines a + bi lies: i acts there as c. */
export const onLine = ([a, b]: Place, c: number, n: number) => mod(a - c * b, n) === 0;
export const turn = ([a, b]: Place, n: number): Place => [mod(-b, n), a];
/** How many elements lie on both lines. */
export const shared = (c: number, d: number, n: number) => gcd(c - d, n);
export const prime = (n: number) => n > 1 && hours(n).every((d) => d < 2 || n % d !== 0);

/* A clock beside its divisors. */
export const divisors = (n: number) => hours(n + 1).filter((d) => d && n % d === 0);
/** The hour with the remainder 1 modulo m that is a multiple of n/m, or −1: where a way back from the small clock sends 1. */
export const back = (n: number, m: number) => hours(n).findIndex((h) => mod(h - 1, m) === 0 && h % (n / m) === 0);
