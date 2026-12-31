"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { CUBE, TETRA, act, length, mirrors, order, rooms, type Group, type V } from "./mirrors.ts";
import { Sphere, Mark, beside, outline } from "./sphere";

const SOLIDS: { name: string; g: Group }[] = [{ name: "Mirrors of the cube", g: CUBE }, { name: "Mirrors of the tetrahedron", g: TETRA }];
const ORDERS = ["123", "132", "213", "321"];
const minus = (x: V): V => [-x[0], -x[1], -x[2]];
/** The corner of a room whose direction is closest to a right angle with the middle of the first room. */
const side = (g: Group): V => rooms(g).flatMap((r) => g.corners.map((c) => act(g, r.word, c))).reduce((b, c) => {
  const far = (x: V) => Math.abs(x[0] * g.middle[0] + x[1] * g.middle[1] + x[2] * g.middle[2]);
  return far(c) < far(b) - 1e-9 ? c : b;
});
const LONGEST = SOLIDS.map(({ g }) => rooms(g).at(-1)!.word);
const SIDES = SOLIDS.map(({ g }) => side(g));
/** A corner that the product carries to the opposite point. Seen from there, no room of the walk lies behind the drawing. */
const AXES = SOLIDS.map(({ g }) => ORDERS.map((c) => rooms(g).flatMap((r) => g.corners.map((v) => act(g, r.word, v))).find((v) => {
  const w = act(g, c, v);
  return Math.hypot(w[0] + v[0], w[1] + v[1], w[2] + v[2]) < 1e-6;
})!));

/** The first room, the opposite one, and two ways to carry the first to the second. Below, the product of the three walls. */
export default function Opposite() {
  const [n, go] = useState(0);
  const [how, by] = useState(0);
  const [c, pick] = useState(0);
  const [k, turn] = useState(0);
  const { g } = SOLIDS[n];
  const far = LONGEST[n];
  const h = order(g, ORDERS[c]);
  const seat = (i: number) => (how === 1 ? minus(beside(g, "", i)) : act(g, far, beside(g, "", i)));
  return (
    <>
      <Choose names={SOLIDS.map((s) => s.name)} at={n} on={(i) => (go(i), turn(0))} label="Which mirrors" />
      <Choose names={["The product of mirrors", <>The map <i>x</i> ↦ −<i>x</i></>, "The product of all three walls"]} at={how} on={(i) => (by(i), turn(0))} label="What to see" />
      <div className="duo">
        <Sphere g={g} centre={how === 2 ? AXES[n][c] : SIDES[n]} radius={2.7} label={how < 2 ? "The rooms on the sphere, the first room and the opposite one" : "The rooms on the sphere, the first room and its images under the powers of the product of the three walls, as far as you have gone"}>
          {(at) => {
            const put = (x: V, t: string, key: string) => <Mark key={key} at={at} x={x} size={0.11} most={0.34}>{t}</Mark>;
            return (
              <>
                <path className="globe__home" d={outline(g, "", at)} />
                {how < 2 ? <path className="globe__end" d={outline(g, far, at)} /> : Array.from({ length: k }, (_, i) => <path key={i} className="globe__end" d={outline(g, ORDERS[c].repeat(i + 1), at)} />)}
                {[0, 1, 2].map((i) => put(beside(g, "", i), String(i + 1), `h${i}`))}
                {how < 2 ? [0, 1, 2].map((i) => put(seat(i), String(i + 1), `o${i}`)) : k > 0 && [0, 1, 2].map((i) => put(act(g, ORDERS[c].repeat(k), beside(g, "", i)), String(i + 1), `c${i}`))}
              </>
            );
          }}
        </Sphere>
        <div>
          {how === 2 && (
            <>
              <Choose names={ORDERS} at={c} on={(i) => (pick(i), turn(0))} label="In which order" />
              <div className="choose">
                <button type="button" disabled={k >= h} onClick={() => turn(k + 1)}>Once more</button>
                <button type="button" disabled={!k} onClick={() => turn(0)}>Begin again</button>
              </div>
            </>
          )}
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            {how < 2 ? (
              <>
                <p>{mirrors(g).length} mirrors and {rooms(g).length} rooms. All {length(g, far)} mirrors lie between the two shaded rooms.</p>
                <p>The numbers in the second room show where the walls 1, 2, 3 of the first room arrive {how ? <>under <i>x</i> ↦ −<i>x</i></> : "under the product of mirrors that carries the first room to the opposite one"}.</p>
              </>
            ) : k >= h ? (
              <p>After <b>{h}</b> times the room is back, with each wall in its old place.</p>
            ) : (
              <p>The product of the three walls was applied {k === 1 ? "once" : `${k} times`}.</p>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
