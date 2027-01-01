"use client";

import { Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Choose, Say, Up, count } from "../ring-shared/parts";
import { angle, closes, direction, type G } from "./directions";
import { Pulled, product, said } from "./number";
import "../ring-circle/circle.css";

const own = kept<{ z: G; n: number }>({ z: [2, 1], n: 14 });
const GIVEN: { name: string; z: G; n: number }[] = [
  { name: "2 + i", z: [2, 1], n: 14 },
  { name: "3 + 2i", z: [3, 2], n: 32 },
  { name: "a diagonal", z: [-2, 2], n: 8 },
  { name: "6 + 3i", z: [6, 3], n: 14 },
];
const R = 128;
const to = (deg: number, r: number) => `${(150 + r * Math.cos((deg * Math.PI) / 180)).toFixed(1)} ${(150 - r * Math.sin((deg * Math.PI) / 180)).toFixed(1)}`;

/** The reader turns by the angle of a grid point of their own, as often as they like. */
export default function OwnTurns() {
  const { z, n } = own.use();
  const none = !z[0] && !z[1];
  const one = none ? 0 : angle(z);
  const d = none ? null : direction(z);
  const back = d && closes(d);
  const all = one * n;
  const off = ((all % 360) + 360) % 360;
  const miss = off > 180 ? 360 - off : off;
  const met = back && n % back === 0;
  const [p, k] = d?.n.size ? [...d.n][0] : [0, 0];
  return (
    <Up>
      <p>
        Turn by the angle of <Pulled z={z} name="your number" on={(to) => own.set({ z: to })} />, <Scrub value={n} min={0} max={60} px={9} label="How many times" on={(v) => own.set({ n: v })} /> times.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.n === n && x.z.join() === z.join())} on={(i) => own.set({ z: GIVEN[i].z, n: GIVEN[i].n })} label="A number to begin with" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square" style={{ maxWidth: 340, margin: "0 auto" }} role="img" aria-label={`The directions after 0 to ${n} times`}>
          <circle cx={150} cy={150} r={R} className="axis" style={{ fill: "none" }} />
          {!none && Array.from({ length: n + 1 }, (_, j) => <path key={j} d={`M150 150L${to(one * j, R)}`} className="axis" />)}
          <path d={`M150 150L${to(0, R + 14)}`} className="chord-a" style={{ strokeWidth: 3 }} />
          {!none && <path d={`M150 150L${to(all, R)}`} className="chord-b" style={{ strokeWidth: 3.5 }} />}
        </svg>
        <Say high="15em">
          {!d ? (
            <p className="big">0 has no direction.</p>
          ) : (
            <>
              <p className="big">{back ? `After ${count(back, "time")} one looks in the first direction again.` : "One never looks in the first direction again."}</p>
              <p>
                {n === 0 || met ? (n ? `After ${n} times it is ${count(Math.round(all / 360), "full turn")}, exactly.` : "Here one has not turned yet.") : `After ${count(n, "time")} one has turned by ${dec(all, 2)}°. ${miss < 0.005 ? "Less than 0.01" : dec(miss, 2)}° ${off > 180 ? "are missing to a full turn" : "are too much"}.`}
              </p>
              <p>
                {back
                  ? `${said(z)} lies on ${z[0] && z[1] ? "a diagonal" : "an axis"}. Its direction is ${product(d)}, and no prime factor of another kind is left.`
                  : `The direction of ${said(z)} is ${product(d)}. After n times the exponent that belongs to ${p} is ${k === 1 ? "n" : k === -1 ? "−n" : `${k < 0 ? "−" : ""}${Math.abs(k)}n`}, and this is 0 only for n = 0.`}
              </p>
            </>
          )}
        </Say>
      </div>
    </Up>
  );
}
