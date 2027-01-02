"use client";

import { Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { Arrow, Name, Plane, Pull, outside, type View } from "../geo-affine/plane";
import { Flag } from "./flag";
import { act, rounds, type Pt } from "./moves";

const own = kept<{ a: number; b: number; r: Pt; done: number }>({ a: 90, b: 60, r: [3, 1], done: 4 });
const VIEW: View = { x0: -8, y0: -8, w: 16, h: 16, u: 28 };
const DID = ["Nothing has been done yet.", "Turned about P.", "Turned about P, then about Q.", "Turned about P, about Q, and about P backwards.", "All four turns are done."];

/** Two turns of the reader's own, done forwards and then backwards: what is left is a shift. */
export default function TwoTurns() {
  const { a, b, r, done } = own.use();
  const all = rounds([0, 0], a, r, b);
  const v = act(all[4], [0, 0]);
  const long = Math.hypot(...v);
  const apart = Math.hypot(...r);
  const still = !apart ? "The two centres are one point. Turns about one centre can be exchanged, and nothing is left." : !(a % 360) || !(b % 360) ? "One of the turns moves nothing. So it can be exchanged with the other, and nothing is left." : null;
  const out = outside(VIEW, [{ name: "The flag", p: act(all[done], [0, 1.2]) }]);
  return (
    <>
      <p>
        Turn by <Scrub value={a} min={-180} max={180} step={15} px={9} label="The turn about P" show={(v) => `${signed(v)}°`} on={(a) => own.set({ a })} /> about P, then by <Scrub value={b} min={-180} max={180} step={15} px={9} label="The turn about Q" show={(v) => `${signed(v)}°`} on={(b) => own.set({ b })} /> about Q, then both backwards. Of these four moves <Scrub value={done} min={0} max={4} px={26} label="How many moves are done" on={(done) => own.set({ done })} /> are done. You may pull Q.
      </p>
      <div className="duo">
        <Plane view={VIEW} label="A flag, and its places after each of the moves" over={(svg) => <Pull svg={svg} view={VIEW} p={r} label="The centre Q" on={(r) => own.set({ r })} />}>
          {all.slice(1, done).map((f, i) => (
            <Flag key={i} view={VIEW} f={f} is="pale" />
          ))}
          <Flag view={VIEW} f={all[0]} />
          {done > 0 && <Flag view={VIEW} f={all[done]} is="other" />}
          {done === 4 && long > 0.01 && <Arrow view={VIEW} a={[0, 0]} b={v} is="other" />}
          <Name view={VIEW} p={[0, 0]} dx={-14} dy={22}>P</Name>
          <Name view={VIEW} p={r}>Q</Name>
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {done < 4 ? (
            <>
              <p className="big">{DID[done]}</p>
              <p>{done ? "The orange flag shows the place now, and the pale ones those before." : "The flag stands on P."} {out}</p>
            </>
          ) : still ? (
            <>
              <p className="big">Everything is back in its place.</p>
              <p>{still}</p>
            </>
          ) : (
            <>
              <p className="big">The flag is not turned, but it has moved.</p>
              <p>
                The shift is {dec(long)} long, and the two centres are {dec(apart)} apart. {out}
              </p>
              <p>A figure with these two turns goes on by this shift, again and again. So it is larger than any table.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
