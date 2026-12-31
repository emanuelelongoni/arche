"use client";

import { useState } from "react";
import { Field, view } from "../geo-helly/field";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { CORNERS, kin, list, lists, move, PERMS, spot } from "./sums";
import "../geo-helly/helly.css";
import "./averaging.css";

const v = view(92, [0, 0]);
const KINDS = [
  { name: "three places", n: 3, p: 0 },
  { name: "two places, modulo 2", n: 2, p: 2 },
  { name: "three places, modulo 2", n: 3, p: 2 },
  { name: "three places, modulo 3", n: 3, p: 3 },
];
/** The point stays in the disc of radius 2, so that all six images are in the picture. */
const near = (x: readonly [number, number]): readonly [number, number] => {
  const r = Math.hypot(x[0], x[1]);
  return r <= 2 ? x : [(2 * x[0]) / r, (2 * x[1]) / r];
};
const say = (u: readonly number[]) => `(${u.map((x) => dec(x, 2)).join(", ")})`;

/** A complement of the lists with the sum zero is a point with the sum one. The reader moves it and sees its images. */
export default function OwnCentre() {
  const [k, choose] = useState(0);
  const [p, put] = useState<readonly [number, number]>([0.4, 0.9]);
  const [u, take] = useState<number[] | null>(null);
  const { n, p: q } = KINDS[k];
  const all = q ? lists(n, q) : [];
  const still = u !== null && u.every((x) => x === u[0]);
  const orbit = u ? all.filter((w) => kin(u, w)).length : 0;
  return (
    <>
      <p>Find a list with the sum one that no exchange of places moves.</p>
      <Choose names={KINDS.map((x) => x.name)} at={k} on={(i) => (choose(i), take(null))} label="Places and numbers" />
      {q === 0 ? (
        <div className="duo duo--even">
          <Field v={v} points={[p]} move={(_, x) => put(near(x))} names="u" step={0.05} says="The lists with the sum one. The corners of the triangle are the lists 100, 010 and 001">
            <path className="body" d={v.d(CORNERS)} />
            {PERMS.map((s, i) => {
              const w = spot(move(s, list(p)));
              return <circle key={i} className="ghost" cx={v.x(w)} cy={v.y(w)} r={6} />;
            })}
            <circle className="now" cx={v.x([0, 0])} cy={v.y([0, 0])} r={5.5} />
          </Field>
          <div className="duo__say" aria-live="polite">
            <p className="big">{list(p).every((x) => Math.abs(x - 1 / 3) < 0.005) ? "No exchange moves this list." : "The exchanges move your list."}</p>
            <p>{list(p).every((x) => Math.abs(x - 1 / 3) < 0.005) ? "Your list is (1/3, 1/3, 1/3)." : `Your list is about ${say(list(p))}.`}</p>
            <p>The six exchanges give six images, and some of them can lie on each other. The dot in the middle is their average. Move your point. What does the average do?</p>
          </div>
        </div>
      ) : (
        <>
          <div className="lists" role="group" aria-label="All lists with the sum one" style={{ marginTop: 16 }}>
            {all.map((w) => (
              <button key={String(w)} type="button" aria-pressed={String(u) === String(w)} data-kin={u && kin(u, w) ? "yes" : "no"} onClick={() => take(w)}>
                {say(w)}
              </button>
            ))}
          </div>
          <div className="duo__say" aria-live="polite">
            <p className="big">{!u ? "These are all lists with the sum one." : still ? "This list does not move." : `This list moves. It has ${orbit} images.`}</p>
            <p>{!u ? "Choose one." : still ? "So it spans a complement that is kept." : all.some((w) => w.every((x) => x === w[0])) ? "Look for another one." : "And so do all others. So the lists with the sum zero have no kept complement here."}</p>
          </div>
        </>
      )}
    </>
  );
}
