"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { hits } from "./more";
import { Say, W } from "./parts";

const LENGTHS = [(k: number) => 1 / k, (k: number) => 1 / (k * k), (k: number) => 2 ** -k];
const NAMES = [
  <span key="a">1/k</span>,
  <span key="b">
    1/k<sup>2</sup>
  </span>,
  <span key="c">
    1/2<sup>k</sup>
  </span>,
];
const own = kept({ of: 0, x: 40, K: 60 });
const X = (v: number) => +(14 + v * (W - 28)).toFixed(2);
const LAST = 600;

/** An interval that runs round the circle, a point, and how often it is hit. */
export default function Runner() {
  const { of, x, K } = own.use();
  const { found, start, last } = hits(LENGTHS[of], x / 100, K);
  const from = (start - last + 1) % 1;
  const ends = from + last;
  const n = found.length;
  return (
    <>
      <p>The kth interval begins where the one before has ended. Its length is</p>
      <Choose names={NAMES} at={of} on={(i) => own.set({ of: i })} label="Length of the kth interval" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} 170`} className="art art--square" role="img" aria-label="The present interval, your point, and all the times at which it was hit">
          <path className="axis" d={`M${X(0)} 40H${X(1)}`} />
          <path className="wv-arm" style={{ strokeWidth: 12, strokeLinecap: "butt" }} d={`M${X(from)} 40H${Math.max(X(Math.min(1, ends)), X(from) + 1)}${ends > 1.0001 ? `M${X(0)} 40H${X(ends - 1)}` : ""}`} />
          <circle className="wv-on" cx={X(x / 100)} cy={40} r={7} />
          <text x={W / 2} y={76}>
            the round, with interval number {K}
          </text>
          <path className="axis" d={`M${X(0)} 122H${X(1)}`} />
          {found.map((k) => (
            <path key={k} className="wv-s" d={`M${X(Math.log(k) / Math.log(LAST))} 108V136`} />
          ))}
          <path className="goal" strokeDasharray="4 5" d={`M${X(Math.log(K) / Math.log(LAST))} 100V144`} />
          <text x={W / 2} y={164}>
            the numbers k with a hit
          </text>
        </svg>
        <Say tall="14em">
          <p>
            Your point is <i>x</i> = <Scrub value={x} min={0} max={99} px={5} label="The point x" show={(v) => dec(v / 100, 2)} on={(v) => own.set({ x: v })} />, and the intervals run up to <i>k</i> = <Scrub value={K} min={1} max={LAST} px={2.5} label="How many intervals" on={(v) => own.set({ K: v })} />.
          </p>
          <p className="big">
            Hit {n === 1 ? "once" : `${n} times`}
            {n ? `, the last time at k = ${found[n - 1]}` : ""}.
          </p>
          <p>
            {of === 0
              ? "The intervals become very short, but all together they are infinitely long. So they come round again and again, and there is always a next hit."
              : of === 1
                ? "All lengths together are less than 2. So nobody is hit more than twice. After the last hit the values at your point stay 0."
                : "All lengths together are 1. The intervals go round just once, and every point is hit once. After that the values there stay 0."}
          </p>
        </Say>
      </div>
      <p className="lab">In the lower line equal steps mean equal factors, from k = 1 to k = {LAST}.</p>
    </>
  );
}
