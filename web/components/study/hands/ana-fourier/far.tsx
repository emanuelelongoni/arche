"use client";

import { kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { Begin, drawn, Pull, px, Say, W, type Given } from "./parts";
import { shares } from "./waves";

// The middle of the drawing is the point 0 of the circle, the two ends are the point 1/2.
const NEAR = [0, 0.5, 0.9, 0.7, 0.6, 0.4, 0];
const given = (name: string, l: number[], r: number[]): Given => ({ name, h: [...l, ...NEAR, ...r] });
const OLD = given("nothing", [0, 0, 0], [0, 0, 0]);
const OTHERS = [given("a wall", [-1, -1, -1], [-1, -1, -1]), given("a zigzag", [1, -1, 1], [-1, 1, 1]), given("one side only", [0, 0, 0], [1, 1, 0]), OLD];
const own = kept({ h: OTHERS[0].h, N: 5 });
const LAST = 40;
/** The partial sums in the middle. The middle is half a round away from the first height, so e_n is (-1)^n there. */
const sums = (h: number[]) => {
  let s = 0;
  return shares(h, LAST).map(([re], n) => (s += (n ? 2 : 1) * (n % 2 ? -re : re)));
};

/** The far half of the circle is changed, and the sums at 0 come together all the same. */
export default function Far() {
  const { h, N } = own.use();
  const [a, b] = [sums(OLD.h), sums(h)];
  const all = [...a, ...b];
  const [lo, hi] = [Math.min(...all, 0.4), Math.max(...all, 1)];
  const y = (v: number) => +(236 - (212 * (v - lo)) / (hi - lo)).toFixed(1);
  const x = (n: number) => 18 + n * 10.6;
  const same = h.every((v, j) => v === OLD.h[j]);
  return (
    <>
      <p>The function on the middle half is given. Pull its values on the far half as you like. Or put there</p>
      <Begin given={OTHERS} h={h} set={(v) => own.set({ h: v })} />
      <div className="duo duo--even">
        <Pull h={h} free={(j) => j < 3 || j > 9} set={(v) => own.set({ h: v })} label="A function whose far half can be changed">
          <rect className="gap wv-near" x={px(0.25)} y={12} width={px(0.75) - px(0.25)} height={236} />
          <path className="wv-old" d={drawn(OLD.h)} />
          <path className="wv-f" d={drawn(h)} />
          <circle className="wv-green" cx={px(0.5)} cy={130 - 88 * 0.7} r={5} />
          <text x={px(0.5)} y={152}>
            0
          </text>
        </Pull>
        <svg viewBox={`0 0 ${W} 260`} className="art art--square" role="img" aria-label="The partial sums at 0, before and after the change">
          <path className="wv-edge" d={`M10 ${y(0.7)}H${W - 10}`} />
          <path className="axis" d={`M${x(N)} 14V240`} />
          {a.map((v, n) => (
            <g key={n}>
              <circle className="wv-off" cx={x(n)} cy={y(v)} r={4} />
              <circle className="wv-on" cx={x(n)} cy={y(b[n])} r={3.4} />
            </g>
          ))}
        </svg>
      </div>
      <Say tall="7em">
        <p>
          <i>N</i> = <Scrub value={N} min={0} max={LAST} px={9} label="N" on={(n) => own.set({ N: n })} />. The partial sum at 0 is {dec(a[N], 3)} with nothing on the far half, and {dec(b[N], 3)} with yours.
        </p>
        <p className="big">{same ? "There is nothing on the far half now. Pull something up." : `They differ by ${dec(Math.abs(a[N] - b[N]), 4)}. For N = ${LAST} it is ${dec(Math.abs(a[LAST] - b[LAST]), 4)}.`}</p>
        <p>{same ? "" : "A change on the far half can move every dot, even the last one here. But the difference tends to 0 if N grows."}</p>
      </Say>
      <p className="lab">The second drawing: the partial sums at 0 for N = 0, 1, …, {LAST}: light with nothing on the far half, orange with your values. Dotted: the value 0.7 of the function at 0.</p>
    </>
  );
}
