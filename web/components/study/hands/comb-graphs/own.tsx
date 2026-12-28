"use client";

import { type ReactNode, useState } from "react";
import { Choose, Scrub, kept } from "../kit";
import { count, list } from "../grp-permutations/draw";
import { factorial, pieces, upTo } from "../grp-permutations/perm";
import { type Graph, alike, circle, closing, cut, degrees, drawn, match, missing, sorted, strokes, symmetries, width } from "./graph";
import { Net, usePairs, words } from "./net";

const from = (n: number, l: string): Graph => ({ n, l: l.split(" ").filter(Boolean).map((e) => [+e[0] - 1, +e[1] - 1]) });
const HOUSE = from(5, "12 23 34 45 15 25");
const RING = from(5, "12 23 34 45 15");
const SHOWS = {
  copies: { max: 7, given: { "a house": HOUSE, "a ring": RING, "a claw": from(4, "12 13 14"), "a hook": from(5, "12 23 34 14 45") } },
  missing: { max: 9, given: { "a house": HOUSE, "a ring": RING, "six points": from(6, "12 23 34 45 56 16 14"), "eight points": from(8, "13 14 23 24 34 35 36 45 46 57 58 67 68") } },
  pieces: { max: 8, given: { "three pieces": from(7, "12 23 13 45 56"), "a chain": from(7, "12 23 34 45 56 67"), "no lines": from(5, "") } },
  tree: { max: 8, given: { "one piece": from(6, "12 23 13 34 45 56 46"), "two pieces": from(7, "12 23 34 14 13 56 67"), "a star": from(6, "12 13 14 15 16"), "all lines": from(5, "12 13 14 15 23 24 25 34 35 45") } },
  bottle: { max: 8, given: { "a chain": from(6, "12 23 34 45 56"), "branches": from(6, "12 23 34 25 36"), "a small ring": from(5, "12 23 34 45 24") } },
  strokes: { max: 7, given: { "the house": from(5, "12 15 25 23 34 45 24 35"), "all lines": from(6, "12 13 14 15 16 23 24 25 26 34 35 36 45 46 56"), "a star": from(6, "12 13 14 15 16"), "two triangles": from(5, "12 25 15 13 34 14") } },
};
type Show = keyof typeof SHOWS;
const OF: Record<Show, ReturnType<typeof kept<Graph>>> = (() => {
  const store = (s: Show) => kept<Graph>(Object.values(SHOWS[s].given)[0]);
  const both = store("copies");
  return { copies: both, missing: both, pieces: store("pieces"), tree: store("tree"), bottle: store("bottle"), strokes: store("strokes") };
})();
const COLOURS = ["", "pway--other", "pway--third"];

/** The reader's own drawing: points that are pressed in pairs, and what one part of a reading has to say about it. */
export default function Own({ show = "tree" }: { show?: Show }) {
  const store = OF[show];
  const g = store.use();
  const { max, given } = SHOWS[show];
  const [t, till] = useState(Infinity);
  const [full, isFull] = useState<number | null>(null);
  const set = (h: Graph) => {
    till(Infinity);
    isFull(null);
    store.set(h);
  };
  const two = usePairs((a, b) => {
    const h = drawn(g, a, b);
    const over = show === "bottle" && h.l.length > g.l.length && [a, b].find((x) => degrees(h)[x] > 4);
    if (typeof over === "number") return isFull(over);
    set(h);
  });
  const said = SAYS[show](g, { t: Math.min(t, g.l.length), till, set, full });
  const at = said.at ?? circle(g.n, 200, 150, show === "bottle" ? 94 : 116);
  const examples = Object.entries(given);
  const net = <Net g={g} at={at} W={400} H={300} press={two.press} held={two.held} label={words(g)} {...said.net} />;
  return (
    <>
      <p>
        <Scrub value={g.n} min={1} max={max} px={26} label="How many points" on={(n) => { two.drop(); set(cut(g, n)); }} /> {g.n === 1 ? (show === "bottle" ? "carbon atom" : "point") : show === "bottle" ? "carbon atoms" : "points"}. Press two of them to {show === "bottle" ? "join them by a bond, or to cut it" : "draw a line, or to take it away"}.
      </p>
      <Choose names={examples.map(([k]) => k)} at={examples.findIndex(([, h]) => alike(g, h))} on={(i) => { two.drop(); set(examples[i][1]); }} label="A drawing to begin with" />
      {said.other ? (
        <>
          <div className="duo duo--even">
            {net}
            {said.other}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>{said.say}</div>
        </>
      ) : (
        <div className="duo">
          {net}
          <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>{said.say}</div>
        </div>
      )}
    </>
  );
}

type Hand = { t: number; till: (t: number) => void; set: (g: Graph) => void; full: number | null };
type Said = { say: ReactNode; other?: ReactNode; at?: number[][]; net?: Partial<Parameters<typeof Net>[0]> };
const SAYS: Record<Show, (g: Graph, hand: Hand) => Said> = {
  copies: (g) => {
    const [all, s] = [factorial(g.n), symmetries(g)];
    return {
      say: (
        <>
          <p className="big">
            {all} / {s} = {all / s} {all === s ? "copy" : "copies"}
          </p>
          <p>
            {s === 1
              ? `The drawing has no symmetry but the one that leaves every point where it is. So all ${all} ways to give the names make different lists of lines.`
              : s === all
                ? `Every exchange of names is a symmetry${g.n === 1 ? "" : `, and all ${all} ways to give the names make the same list`}.`
                : `There are ${all} ways to give the names 1 to ${g.n}, and each list of lines arises ${s === 2 ? "twice" : `${s} times`}: the drawing has ${s} symmetries.`}
          </p>
          {g.n > 1 && <p>The missing lines have the same symmetries. So there are as many copies of them.</p>}
        </>
      ),
    };
  },
  missing: (g) => {
    const h = missing(g);
    const [m, k, all] = [g.l.length, h.l.length, (g.n * (g.n - 1)) / 2];
    const f = m === k ? match(g, h) : null;
    const seats = circle(g.n, 200, 150, 116);
    const [d, e] = [sorted(degrees(g)), sorted(degrees(h))];
    return {
      other: <Net g={h} at={f ? upTo(g.n).map((y) => seats[f.indexOf(y)]) : seats} W={400} H={300} line={() => "pway--other"} label={`The missing lines. ${words(h)}`} />,
      say: (
        <>
          <p className="big">
            {f ? "The same shape." : all % 2 ? `${all} pairs of points: they cannot be halved.` : m !== k ? `${count(m, "line")}, and ${k} missing.` : "As many lines as missing ones, and yet another shape."}
          </p>
          <p>
            {f
              ? g.n === 1 ? "One point has no lines, and none are missing." : `On the right each point of the missing lines has been moved to where it fits: ${upTo(g.n).map((x) => `${x + 1} ↦ ${f[x] + 1}`).join(", ")}.`
              : all % 2
                ? `You have ${count(m, "line")}, and ${k} ${k === 1 ? "is" : "are"} missing. With ${g.n} points these numbers are never equal.`
                : m !== k
                  ? `Each must be ${all / 2}. ${m < k ? `Draw ${(k - m) / 2} more.` : `Take ${(m - k) / 2} away.`}`
                  : d.join() !== e.join()
                    ? `On the left the points have ${list(d)} neighbours, on the right ${list(e)}. An isomorphism would preserve these numbers.`
                    : `Even the numbers of neighbours agree, ${list(d)} on both sides. But no way to match the points respects all lines.`}
          </p>
        </>
      ),
    };
  },
  pieces: (g) => {
    const ps = pieces(g.n, g.l);
    const of = (x: number) => ps.findIndex((p) => p.includes(x));
    return {
      net: { names: (x) => of(x) + 1, look: (x) => (ps.length > 1 && of(x) === 0 ? "spot--on" : "") },
      say: (
        <>
          <p className="big">{ps.length === 1 ? "One piece: connected." : `${ps.length} pieces.`}</p>
          <p>
            {ps.length === 1
              ? "A function that has the same value at neighbours has one value only. And however you divide the points into two non-empty sets, some line goes across."
              : `The numbers are a function that has the same value at neighbours, and it takes ${ps.length} values. No such function takes more.`}
          </p>
          <p>
            {ps.length === 1
              ? g.n === 1 ? "There is nothing to divide." : `From each point to each other one ${width(g) === 1 ? "one step is" : `${width(g)} steps are`} enough.`
              : `Put the dark ${ps[0].length === 1 ? "point" : "points"} on one side and all others on the other: no line goes across.`}
          </p>
        </>
      ),
    };
  },
  tree: (g, { set }) => {
    const c = pieces(g.n, g.l).length;
    const [n, m, over] = [g.n, g.l.length, closing(g)];
    const r = m - n + c;
    const seats = circle(n, 200, 150, 116);
    return {
      net: {
        line: (i) => (over[i] ? "pway--other" : ""),
        children: g.l.map(([a, b], i) => {
          const s = 0.36;
          return (
            <g key={`${a} ${b}`} transform={`translate(${Math.round(seats[a][0] * (1 - s) + seats[b][0] * s)} ${Math.round(seats[a][1] * (1 - s) + seats[b][1] * s)})`}>
              <circle r={10} fill="var(--field)" />
              <text y={5} className="small">{i + 1}</text>
            </g>
          );
        }),
      },
      say: (
        <>
          <p className="big">{r ? `${count(r, "line")} ${r === 1 ? "closes" : "close"} a cycle.` : c === 1 ? "A tree." : "No cycle, but not one piece."}</p>
          <p>
            {count(m, "line")}, {count(n, "point")}, {count(c, "piece")}: {m} − {n} + {c} = {r}.
          </p>
          <p>
            {r === 0
              ? c === 1 ? "Each line has joined two pieces, and none can be spared." : `Each line has joined two pieces. ${count(c - 1, "more line")} between different pieces would make a tree.`
              : m === n - 1 ? `There are ${n} − 1 lines, as in a tree. But not all have joined two pieces, so ${c} pieces are left.` : "The small numbers say in which order the lines were drawn. In another order other lines may close the cycles, but not more and not fewer."}
          </p>
          {r > 0 && (
            <p className="hands__acts">
              <button type="button" className="btn" onClick={() => set({ n, l: [...g.l].reverse() })}>Draw them in the opposite order</button>
            </p>
          )}
        </>
      ),
    };
  },
  bottle: (g, { full }) => {
    const [k, d, c] = [g.n, degrees(g), pieces(g.n, g.l).length];
    const h = 4 * k - 2 * g.l.length;
    const r = g.l.length - k + c;
    const seats = k === 1 ? [[200, 150]] : circle(k, 200, 150, 94);
    return {
      at: seats,
      net: {
        names: () => "C",
        under: seats.flatMap(([x, y], i) => {
          const free = 4 - d[i];
          const out = Math.atan2(y - 150, x - 200) - (k === 1 ? Math.PI / 2 : 0);
          return upTo(free).map((j) => {
            const a = out + (j - (free - 1) / 2) * (k === 1 ? Math.PI / 2 : 0.62);
            const [p, q] = [x + 44 * Math.cos(a), y + 44 * Math.sin(a)].map((v) => Math.round(v * 10) / 10);
            return (
              <g key={`${i} ${j}`}>
                <path className="pway pway--pale" d={`M${x} ${y}L${p} ${q}`} />
                <circle cx={p} cy={q} r={7} className="net__h" />
              </g>
            );
          });
        }),
      },
      say: (
        <>
          <p className="big">
            {k} carbon, {h} hydrogen.
          </p>
          <p>
            {c === 1
              ? `${count(k + h, "atom")} and ${count(g.l.length + h, "bond")}. ${r ? `${r === 1 ? "One bond closes" : `${r} bonds close`} a cycle, and each of these costs two hydrogen atoms: 2 · ${k} + 2 − 2 · ${r} = ${h}.` : `No ring, so there are 2 · ${k} + 2 hydrogen atoms, whatever the shape.`}`
              : `These are ${c} separate molecules, and no longer one.`}
          </p>
          <p>
            {full !== null ? "This carbon atom has all its four bonds." : c === 1 && k === 6 ? (h === 12 ? "As many as on the bottle. Is it the only shape with these numbers?" : `On the bottle there are 12 hydrogen atoms. ${h > 12 ? "What do you have to change?" : "You have too many rings."}`) : "Hydrogen atoms take all bonds that are left."}
          </p>
        </>
      ),
    };
  },
  strokes: (g, { t, till }) => {
    const [ss, d, m] = [strokes(g), degrees(g), g.l.length];
    const odd = upTo(g.n).filter((x) => d[x] % 2);
    const when = new Map<string, [number, number]>();
    let k = 0;
    ss.forEach((s, j) => s.slice(1).forEach((y, i) => when.set([Math.min(s[i], y), Math.max(s[i], y)].join(), [j, ++k])));
    const parts = pieces(g.n, g.l).filter((p) => p.length > 1).length;
    return {
      net: {
        look: (x) => (d[x] % 2 ? "spot--other" : d[x] ? "" : "spot--stays"),
        line: (i) => {
          const [j, at] = when.get(g.l[i].join())!;
          return at > t ? "pway--pale" : COLOURS[j % 3];
        },
      },
      say: (
        <>
          <p className="big">{m === 0 ? "Nothing to draw." : `${odd.length || "No"} odd ${odd.length === 1 ? "point" : "points"}: ${ss.length === 1 ? "one stroke" : `${ss.length} strokes`}.`}</p>
          {m > 0 && (
            <>
              <p>
                {ss.length > 3 ? "" : ss.map((s, i) => `${ss.length > 1 ? `${["The first", "The second", "The third"][i]} goes` : "It goes"} ${s.map((x) => x + 1).join(" ")}. `)}
                {parts > 1 ? `There are ${parts} pieces, and each needs a stroke of its own.` : odd.length === 0 ? "It ends where it began." : ss.length === 1 ? "It leads from one odd point to the other." : "Each odd point is an end of one stroke."}
              </p>
              <p>
                <Scrub value={t} min={0} max={m} px={22} label="How many lines have been drawn" on={till} /> of {count(m, "line")} drawn. Go back and follow the pencil.
              </p>
            </>
          )}
        </>
      ),
    };
  },
};
