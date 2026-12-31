"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { STRIPS, common, crowded } from "./strips";
import "./own-strips.css";

const GIVEN = [
  { name: "five of eight", set: [0, 1, 3, 5, 6] },
  { name: "every second one", set: [0, 2, 4, 6] },
  { name: "the left half", set: [0, 1, 2, 3] },
  { name: "three", set: [0, 3, 7] },
];
const U = 29; // half a strip
/** A number of halves in words and digits. */
const strips = (h: number) => (h === 1 ? "half a strip" : `${h % 2 ? `${h > 1 ? h >> 1 : ""}½` : h / 2} ${h === 2 ? "strip" : "strips"}`);

/** The reader fills strips of a stick and moves the picture to the right. Must the set meet its copy? */
export default function OwnStrips() {
  const [set, setSet] = useState(GIVEN[0].set);
  const [t, setT] = useState(2);
  const both = common(set, t);
  const meet = both.reduce((s, [a, b]) => s + b - a, 0);
  const toggle = (i: number) => setSet(set.includes(i) ? set.filter((x) => x !== i) : [...set, i].sort((a, b) => a - b));
  const need = 4 * set.length;
  const room = 2 * STRIPS + t;
  return (
    <>
      <p>
        Fill the strips of the upper stick as you like, or empty them. Below lies the same set, moved to the right by <Scrub value={t} min={1} max={8} px={16} label="The shift, in halves of a strip" show={strips} on={setT} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.set.join() === set.join())} on={(i) => setSet(GIVEN[i].set)} label="A set to begin with" />
      <svg viewBox={`0 0 ${40 + (2 * STRIPS + 8) * U} 232`} className="art" role="group" aria-label="The set and its copy">
        {Array.from({ length: STRIPS }, (_, i) => (
          <g key={i} className="pick" role="button" tabIndex={0} aria-pressed={set.includes(i)} aria-label={`Strip ${i + 1}`} onClick={() => toggle(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), toggle(i))}>
            <rect className="hit" x={20 + 2 * i * U} y={0} width={2 * U} height={78} />
            <rect className={set.includes(i) ? "strip" : "slot"} x={21 + 2 * i * U} y={8} width={2 * U - 2} height={58} />
          </g>
        ))}
        {set.map((i) => (
          <rect key={i} className="strip--copy" x={21 + (2 * i + t) * U} y={84} width={2 * U - 2} height={58} />
        ))}
        {both.map(([a, b]) => (
          <rect key={a} className="strip--both" x={20 + a * U} y={160} width={(b - a) * U} height={14} />
        ))}
        <path className="axis" d={`M20 167H${20 + room * U}M20 160v14M${20 + room * U} 160v14`} />
        <text x={20 + (room * U) / 2} y={214}>
          {meet ? "black: what they have in common" : "nothing in common"}
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em", "--say-narrow": "13.5em" } as React.CSSProperties}>
        <p className="big">{!set.length ? "The empty set meets no copy of itself." : crowded(set, t) ? "They must meet, however you choose the strips." : meet ? "They meet, but there would be room to avoid it." : "They do not meet. There is room for both."}</p>
        <p>
          The set and its copy have together the length of {strips(need)}, and they lie in an interval of {strips(room)}.{" "}
          {!set.length
            ? "A set of length 0 need not contain any distance."
            : crowded(set, t)
              ? `So at least ${strips(need - room)} of it ${need - room <= 2 ? "is" : "are"} covered twice, and there are two points of the set at this distance.`
              : meet
                ? "So the lengths alone do not force them to meet. Try to move the strips so that they do not, or make the shift smaller."
                : `Fill more strips, or make the shift smaller. With the ${set.length} strips you have, ${2 * set.length > STRIPS ? `every shift of less than ${strips(need - 2 * STRIPS)} is enough` : "no shift is small enough to be sure, wherever they lie"}.`}
        </p>
      </div>
    </>
  );
}
