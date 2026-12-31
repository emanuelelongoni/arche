"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { BallHeap } from "./ball-heap";
import { moved, own } from "./own";
import { apart, crowded, nearest, pairs, spiral } from "./sphere";

const say = (h: string) => ({ "--say": h }) as React.CSSProperties;

/** Twelve balls that are moved from the pile of oranges, all at once. */
function Loosen() {
  const { far } = own.use();
  const [view, turn] = useState({ yaw: 24, tilt: 16 });
  const points = moved(far);
  const { angle } = nearest(points);
  return (
    <div className="duo">
      <BallHeap points={points} kinds={points.map(() => "outer")} view={view} turn={turn} label={`Twelve balls round one; the smallest angle is ${dec(angle, 1)} degrees`} />
      <div className="duo__say" aria-live="polite" style={say("13em")}>
        <p>
          Pull the number to roll them all at once: <Scrub value={far} min={0} max={100} step={4} px={9} label="How far the balls have moved" show={(v) => `${v} of 100`} on={(v) => own.set({ far: v })} />
        </p>
        <p className="big">The smallest angle is {dec(angle, 1)}°.</p>
        <p>
          {far === 0
            ? "This is the pile of oranges. Each outer ball touches four others."
            : far === 100
              ? "The outer balls touch again, but only two by two."
              : "No outer ball touches another one. Each could be pushed about a little by itself."}
        </p>
      </div>
    </div>
  );
}

/** Thirteen balls that are pushed about one by one. */
function Thirteen() {
  const { thirteen: points } = own.use();
  const [view, turn] = useState({ yaw: 20, tilt: 20 });
  const bad = crowded(points);
  const { angle } = nearest(points);
  const many = pairs(points);
  return (
    <>
      <div className="duo">
        <BallHeap points={points} kinds={bad.map((b) => (b ? "crowded" : "outer"))} view={view} turn={turn} move={(i, to) => own.set({ thirteen: points.map((p, j) => (i === j ? to : p)) })} label={`Thirteen balls round one; the smallest angle is ${dec(angle, 1)} degrees`} />
        <div className="duo__say" aria-live="polite" style={say("10em")}>
          <p className="big">The smallest angle is {dec(angle, 1)}°.</p>
          <p>
            {many === 1 ? "One pair of balls overlaps" : `${many} pairs of balls overlap`}. The balls that do are coloured. Pull a ball that is in front until it is free, or pull beside the balls to see the other side.
          </p>
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => own.set({ thirteen: apart(points) })}>
          Push them apart
        </button>
        <button type="button" className="drill__link" onClick={() => own.set({ thirteen: spiral(13) })}>
          Begin again
        </button>
      </p>
    </>
  );
}

export default function Balls({ show = "loosen" }: { show?: "loosen" | "thirteen" }) {
  return show === "loosen" ? <Loosen /> : <Thirteen />;
}
