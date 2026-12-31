"use client";

import { useMemo, type ReactNode } from "react";
import { act, dot, paper, rooms, way, type Group, type V } from "./mirrors.ts";
import "./mirrors.css";

const R = 3.1;
/** One unit of the flat sphere in units of the drawing. */
const K = 50;
const big = (f: (x: V) => [number, number]) => (x: V): [number, number] => f(x).map((v) => K * v) as [number, number];
const line = (ps: [number, number][]) => ps.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");

/** The mirrors cut a sphere into rooms, and the sphere is drawn flat. The three kinds of walls have three looks. With `half` only the half around the centre is drawn. */
export function Sphere({ g, centre, radius = R, half = false, label, press, children }: { g: Group; centre?: V; radius?: number; half?: boolean; label: string; press?: (word: string) => void; children: (at: (x: V) => [number, number], size: number) => ReactNode }) {
  const at = useMemo(() => big(paper(g, centre)), [g, centre]);
  const { walls, all } = useMemo(() => {
    const all = rooms(g);
    const walls = [0, 1, 2].map((i) => {
      const seen = new Set<string>();
      let d = "";
      for (const r of all) {
        const [a, b] = [0, 1, 2].filter((j) => j !== i).map((j) => act(g, r.word, g.corners[j]));
        const key = [a, b].map((v) => v.map((x) => (Math.round(x * 1e4) + 0).toString()).join()).sort().join("|");
        if (seen.has(key)) continue;
        seen.add(key);
        // The point opposite to the centre has no place on the paper. A wall that ends there runs out of the picture.
        d += line(way(a, b, 24).filter((q) => 1 + dot(q, centre ?? g.centre) > 1e-4).map(at).filter(([x, y]) => Math.hypot(x, y) < (half ? 1.001 : 40) * K));
      }
      return d;
    });
    return { walls, all };
  }, [g, at, half, centre]);
  const near = (x: number, y: number) => all.reduce((best, r) => {
    const far = (q: V) => { const [u, v] = at(q).map((c) => c / K); return Math.hypot(u - x, v - y) / (1 + u * u + v * v); };
    return far(r.middle) < far(best.middle) ? r : best;
  }, all[0]);
  return (
    <svg viewBox={`${-radius * K} ${-radius * K} ${2 * radius * K} ${2 * radius * K}`} className="art art--square globe" role="img" aria-label={label} onClick={press && ((ev) => {
      const b = ev.currentTarget.getBoundingClientRect();
      press(near(((ev.clientX - b.left) / b.width * 2 - 1) * radius, ((ev.clientY - b.top) / b.height * 2 - 1) * radius).word);
    })}>
      {walls.map((d, i) => <path key={i} className={`globe__wall globe__wall--${i + 1}`} d={d} />)}
      {children(at, radius * K)}
    </svg>
  );
}

export const path = (at: (x: V) => [number, number], ps: V[]) => line(ps.map(at));
/** The outline of the room of a word. */
export const outline = (g: Group, word: string, at: (x: V) => [number, number]) => `${path(at, [0, 1, 2].flatMap((i) => way(act(g, word, g.corners[i]), act(g, word, g.corners[(i + 1) % 3]), 24)))}Z`;
/** How far the walls of the room of a word stay from its middle on the paper. */
export const space = (g: Group, word: string, at: (x: V) => [number, number]) => {
  const [u, v] = at(act(g, word, g.middle));
  const edge = [0, 1, 2].flatMap((i) => way(act(g, word, g.corners[i]), act(g, word, g.corners[(i + 1) % 3]), 60)).filter((q) => 1 + dot(q, g.centre) > 1e-4);
  return Math.min(...edge.map((q) => { const [x, y] = at(q); return Math.hypot(x - u, y - v); }));
};
/** A place in the room of the word, close to wall i, for its number. */
export const beside = (g: Group, word: string, i: number): V => {
  const [a, b] = [0, 1, 2].filter((j) => j !== i).map((j) => g.corners[j]);
  const m = way(a, b, 2)[1];
  return act(g, word, way(m, g.middle, 100)[34]);
};
/** A number that stands at x and grows with the room around it. */
export function Mark({ at, x, size, most, children }: { at: (x: V) => [number, number]; x: V; size: number; most: number; children: ReactNode }) {
  const [u, v] = at(x);
  const s = Math.min(size * (1 + (u * u + v * v) / (K * K)), most) * K;
  return <text x={u} y={v + s * 0.35} style={{ fontSize: s }}>{children}</text>;
}
