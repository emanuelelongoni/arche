import { QQ, columns, q, solve, type Q } from "../lin-shared/exact.ts";

export type V3 = [number, number, number];
/** Who sits on a chair: one of the spanning list w, or one of the newcomers u. */
export type Seat = { kind: "w" | "u"; no: number; v: V3 };
export const FIRST: Seat[] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map((v, i) => ({ kind: "w", no: i + 1, v: v as V3 }));
/** How the newcomer is made of those who sit. They are always a basis, so there is exactly one way. */
export const made = (seats: Seat[], v: V3): Q[] =>
  solve(
    QQ,
    columns(seats.map((s) => s.v.map((n) => q(n))), 3),
    v.map((n) => q(n)),
  ).x!;
/** The chairs of the w that the newcomer can take. */
export const free = (seats: Seat[], v: V3) => made(seats, v).flatMap((c, i) => (seats[i].kind === "w" && c[0] ? [i] : []));
