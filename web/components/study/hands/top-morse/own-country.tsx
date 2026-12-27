"use client";

import { Choose, kept } from "../kit";
import { round } from "../contours";
import { count, island, kind, lower, ranks, shuffled, swap, torus, triangles, wet, type Rings } from "./landscape";
import "./surface.css";

const isle = island();
const bump = (peaks: [number, number, number][]) => ranks([...isle.places.map(([x, y]) => Math.max(...peaks.map(([a, b, h]) => h - Math.hypot(x - a, y - b)))), -99]);
/** Seven summits: the middle and every second corner of the coast. */
const seven = () => {
  const out = isle.places.map(([x, y]) => Math.hypot(x, y));
  const coast = isle.rings[isle.sea];
  return ranks([...out.map((r, i) => (r < 0.1 ? 90 : r < 1.1 ? 40 + i : coast.indexOf(i) % 2 ? 80 + i : i)), -99]);
};
const M = 4;
const wheel = torus(M, M);
const ISLES = [
  { name: "two summits", h: bump([[-1.1, 0.3, 5], [1.3, -0.5, 4.6]]) },
  { name: "seven summits", h: seven() },
];
/** Upright: the height goes round with the short way and with the long way. */
const upright = ranks(wheel.map((_, k) => -Math.cos(((Math.floor(k / M) + 0.2) * 2 * Math.PI) / M) * (2.2 + Math.cos((((k % M) + 0.15) * 2 * Math.PI) / M))));

const own = kept({ ball: ISLES[0].h, wheel: upright, at: 9, seed: 1, water: 0 });
const SIGN = { pit: "pit", peak: "peak", slope: "", pass: "pass" };
type Corner = { v: number; x: number; y: number; ghost?: boolean };

/** The island, drawn with the sea all around it. */
function isleNet() {
  const corners: Corner[] = isle.places.map(([x, y], v) => ({ v, x: round(300 + x * 96), y: round(235 - y * 96) }));
  const edges = isle.rings.flatMap((r, v) => r.filter((w) => v < w && w !== isle.sea).map((w) => [corners[v], corners[w]]));
  const beaches = isle.rings[isle.sea].map((v) => {
    const [x, y] = [corners[v].x - 300, corners[v].y - 235];
    const r = Math.hypot(x, y);
    return [corners[v], { v: isle.sea, x: round(300 + (x / r) * (r + 38)), y: round(235 + (y / r) * (r + 38)) }];
  });
  const tiles = triangles(isle.rings).filter((t) => !t.includes(isle.sea)).map((t) => t.map((v) => corners[v]));
  return { corners, edges: [...edges, ...beaches], tiles };
}
/** The ring, cut open twice: the right side is the left side again, and the upper side the lower one. */
function wheelNet() {
  const place = (i: number, j: number): Corner => ({ v: (i % M) * M + (j % M), x: 90 + i * 105, y: 430 - j * 98, ghost: i === M || j === M });
  const all = Array.from({ length: (M + 1) ** 2 }, (_, k) => place(Math.floor(k / (M + 1)), k % (M + 1)));
  const [edges, tiles]: Corner[][][] = [[], []];
  for (let i = 0; i <= M; i++)
    for (let j = 0; j <= M; j++) {
      if (i < M) edges.push([place(i, j), place(i + 1, j)]);
      if (j < M) edges.push([place(i, j), place(i, j + 1)]);
      if (i < M && j < M) {
        edges.push([place(i, j), place(i + 1, j + 1)]);
        tiles.push([place(i, j), place(i + 1, j), place(i + 1, j + 1)], [place(i, j), place(i + 1, j + 1), place(i, j + 1)]);
      }
    }
  return { corners: all, edges, tiles };
}
const NETS = { ball: isleNet(), wheel: wheelNet() };

/** A whole landscape made of triangles. The reader changes the heights (`heights`) or lets the water rise (`water`), on the island with its sea or on a ring (`on=ring`). */
export default function OwnCountry({ show = "heights", on = "island" }: { show?: "heights" | "water"; on?: "island" | "ring" }) {
  const all = own.use();
  const ball = on === "island";
  const rings: Rings = ball ? isle.rings : wheel;
  const h = ball ? all.ball : all.wheel;
  const put = (to: number[]) => own.set(ball ? { ball: to } : { wheel: to });
  const { corners, edges, tiles } = NETS[ball ? "ball" : "wheel"];
  const at = Math.min(all.at, (ball ? isle.places.length : rings.length) - 1);
  const k = show === "water" ? Math.min(all.water, rings.length) : 0;
  const { pits, passes, peaks } = count(rings, h);
  const under = (v: number) => h[v] < k;
  const last = k ? h.indexOf(k - 1) : -1;
  const what = last < 0 ? null : kind(lower(rings, h, last));
  const change = what ? (what.kind === "pit" || what.kind === "peak" ? 1 : -what.passes) : 0;
  const shift = (by: 1 | -1) => put(swap(h, at, by));
  // The sea is deep: on the island nobody sinks below it.
  const free = (by: 1 | -1) => (by > 0 ? h[at] < rings.length - 1 : h[at] > (ball ? 1 : 0));
  const step = (by: number) => own.set({ water: Math.max(0, Math.min(rings.length, k + by)) });
  return (
    <>
      <p>
        {show === "water"
          ? "Let the water rise over your island, corner by corner. The sea around it is the first corner."
          : ball
            ? "An island, with the sea around it as one more corner, number 0. The numbers are the heights, from the lowest to the highest. Touch a corner, and raise it or lower it. Can you change the sum?"
            : "A ring, cut open twice so that it lies flat. The pale corners on the right and at the top are the ones on the left and at the bottom, seen again. Touch a corner, and raise it or lower it."}
      </p>
      {ball && <Choose names={ISLES.map((g) => g.name)} at={ISLES.findIndex((g) => g.h.every((x, i) => x === h[i]))} on={(i) => own.set({ ball: ISLES[i].h })} label="An island" />}
      <div className="duo">
        <svg viewBox="0 0 600 470" className="art art--square" role="group" aria-label={ball ? "An island made of triangles" : "A ring made of triangles, cut open"}>
          {ball && <circle className="shore" cx={300} cy={235} r={234} />}
          {tiles.map((t, i) => (
            <path key={i} className="tile" data-wet={t.every((c) => under(c.v)) || undefined} d={`M${t.map((c) => `${c.x} ${c.y}`).join("L")}Z`} />
          ))}
          {edges.map(([a, b], i) => (
            <path key={i} className="net" data-wet={(under(a.v) && under(b.v)) || undefined} d={`M${a.x} ${a.y}L${b.x} ${b.y}`} />
          ))}
          {corners.map((c, i) => {
            const { kind: what, passes: p } = kind(lower(rings, h, c.v));
            const pick = () => own.set({ at: c.v });
            const mine = show === "water" ? c.v === last : c.v === at;
            return (
              <g
                key={i}
                className="corner"
                data-kind={what}
                data-wet={under(c.v) || undefined}
                data-on={mine || undefined}
                data-ghost={c.ghost || undefined}
                transform={`translate(${c.x} ${c.y})`}
                {...(show === "heights" && !c.ghost
                  ? {
                      role: "button",
                      tabIndex: 0,
                      "aria-pressed": mine,
                      "aria-label": `Height ${h[c.v]}${SIGN[what] && `, ${SIGN[what]}`}`,
                      onKeyDown: (e: React.KeyboardEvent) => {
                        const by = { ArrowUp: 1, ArrowDown: -1 }[e.key];
                        if (e.key !== "Enter" && e.key !== " " && !by) return;
                        e.preventDefault();
                        pick();
                        if (by && c.v === at && free(by as 1 | -1)) shift(by as 1 | -1);
                      },
                    }
                  : {})}
                onClick={show === "heights" ? pick : undefined}
              >
                <circle r={21} />
                <text y={6}>{h[c.v]}</text>
                {p > 1 && (
                  <text x={34} y={-14} className="num--goal">
                    ×{p}
                  </text>
                )}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {show === "water" ? (
            <>
              <p className="big">{k === 0 ? "All is dry, and N = 0." : `N = ${String(wet(rings, h, k)).replace("-", "−")}`}</p>
              <p>
                {!what
                  ? "The first to get wet is the sea."
                  : last === isle.sea && ball
                    ? "The sea has come in. It is a pit, and N has changed by 1."
                    : what.kind === "pit"
                      ? "The last corner was a pit. The water has come up in the middle of dry land, and N has changed by 1."
                      : what.kind === "peak"
                        ? "The last corner was a peak. A piece of dry land has disappeared, and N has changed by 1."
                        : what.kind === "slope"
                          ? "The last corner was on a slope. N has not changed."
                          : `The last corner counts as ${what.passes === 1 ? "one pass" : `${what.passes} passes`}. N has changed by −${-change}.`}
              </p>
              <p>{k === rings.length ? "Now everything is wet." : `${k} of ${rings.length} corners are wet.`}</p>
              <p className="hands__acts">
                {k < rings.length && (
                  <button type="button" className="drill__link" onClick={() => step(1)}>
                    The next corner
                  </button>
                )}
                {k < rings.length && (
                  <button type="button" className="drill__link" onClick={() => step(rings.length)}>
                    To the top
                  </button>
                )}
                {k > 0 && (
                  <button type="button" className="drill__link" onClick={() => step(-rings.length)}>
                    Let it run off
                  </button>
                )}
              </p>
            </>
          ) : (
            <>
              <p>
                {pits} {pits === 1 ? "pit" : "pits"}
                {ball && (pits === 1 ? " (the sea)" : " (one is the sea)")}, {passes} {passes === 1 ? "pass" : "passes"}, {peaks} {peaks === 1 ? "peak" : "peaks"}.
              </p>
              <p className="big">
                {pits} − {passes} + {peaks} = {pits - passes + peaks}
              </p>
              <p className="lab">
                {rings.length} − {rings.reduce((s, r) => s + r.length, 0) / 2} + {triangles(rings).length} = {ball ? 2 : 0} is the count of corners, edges and triangles.
              </p>
              <p className="hands__acts">
                {free(1) && (
                  <button type="button" className="drill__link" onClick={() => shift(1)}>
                    Raise it
                  </button>
                )}
                {free(-1) && (
                  <button type="button" className="drill__link" onClick={() => shift(-1)}>
                    Lower it
                  </button>
                )}
                <button
                  type="button"
                  className="drill__link"
                  onClick={() => {
                    const seed = own.now().seed + 1;
                    own.set({ seed });
                    put(ball ? [...shuffled(isle.places.length, seed).map((x) => x + 1), 0] : shuffled(rings.length, seed));
                  }}
                >
                  All heights anew
                </button>
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
