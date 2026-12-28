"use client";

import { useEffect, useRef, useState, type CSSProperties, type KeyboardEvent } from "react";
import { Choose } from "../kit";
import { clamp } from "../numbers";
import { paint, surface, type Surface } from "./paint";
import { DIRECTIONS, lines, ripple, shares, tyre, type Ring } from "./ripples";
import "./ripples.css";

const [W, H] = [900, 820];
const COUNTS = [12, 24];
/** What part of the missing amount each set of ripples adds here. */
const SHARE = 0.9;
const NAMES = ["the bare tyre", "12 ripples", "ripples upon ripples"];
const SAYS = [
  "The tyre is too short everywhere, and in some places far more than in others.",
  "The first ripples stand across the lines around the hole. These lines have become longer, above all the short ones on the inner side. The lines around the tube were not meant to change, and on the average they hardly do. With only 12 ripples the error is still large.",
  "The second ripples run aslant, twice around the hole while they run once around the tube. They lengthen both kinds of lines. A third set, in the mirrored direction, would come next, and it would have to be much finer still.",
];

const made: { ring: Ring; surface: Surface }[] = [];
/** The ring with the first `k` sets of ripples. Each is made from the one before, when it is first asked for. */
function upTo(k: number) {
  while (made.length <= k) {
    const i = made.length - 1;
    const ring = i < 0 ? tyre(600, 480, 0.09, 0.04) : ripple(made[i].ring, DIRECTIONS[i], COUNTS[i], (E, F, G) => SHARE * shares(1 - E, -F, 1 - G)[i]);
    made.push({ ring, surface: surface(ring) });
  }
  return made[k];
}

const cent = ([a, b]: [number, number]) => {
  const [x, y] = [Math.round(100 * a), Math.round(100 * b)];
  return x === y ? `${x}%` : `${x}% to ${y}%`;
};

/** A tyre that is too short, and the first two sets of ripples on it. The reader turns it and adds the ripples. */
export default function RippledRing() {
  const canvas = useRef<HTMLCanvasElement>(null);
  const from = useRef<{ x: number; y: number; turn: number; tilt: number } | null>(null);
  const [k, setK] = useState(0);
  const [view, setView] = useState({ turn: 20, tilt: 52 });
  const [measured, setMeasured] = useState<{ k: number; hole: string; tube: string } | null>(null);
  const put = (turn: number, tilt: number) => setView({ turn: ((Math.round(turn) % 360) + 360) % 360, tilt: clamp(Math.round(tilt), 35, 90) });
  useEffect(() => {
    const frame = requestAnimationFrame(() => {
      const { ring, surface: s } = upTo(k);
      paint(canvas.current!, s, (view.turn * Math.PI) / 180, (view.tilt * Math.PI) / 180);
      setMeasured((m) => {
        if (m?.k === k) return m;
        const l = lines(ring);
        return { k, hole: cent(l.hole), tube: cent(l.tube) };
      });
    });
    return () => cancelAnimationFrame(frame);
  }, [k, view]);
  const key = (e: KeyboardEvent) => {
    const step = { ArrowLeft: [-6, 0], ArrowRight: [6, 0], ArrowUp: [0, -6], ArrowDown: [0, 6] }[e.key];
    if (!step) return;
    e.preventDefault();
    put(view.turn + step[0], view.tilt + step[1]);
  };
  return (
    <>
      <p>A round tyre that is too small for the sheet. Add the ripples, and turn the ring.</p>
      <Choose names={NAMES} at={k} on={setK} label="Sets of ripples" />
      <div className="duo">
        <canvas
          ref={canvas}
          width={W}
          height={H}
          className="ripples__ring"
          role="slider"
          tabIndex={0}
          aria-label="Turn the ring"
          aria-valuemin={0}
          aria-valuemax={359}
          aria-valuenow={view.turn}
          aria-valuetext={`${NAMES[k]}, turned by ${view.turn} degrees, tilted by ${view.tilt} degrees`}
          onKeyDown={key}
          onPointerDown={(e) => {
            from.current = { x: e.clientX, y: e.clientY, ...view };
            e.currentTarget.setPointerCapture(e.pointerId);
          }}
          onPointerMove={(e) => {
            const f = from.current;
            if (f) put(f.turn + (e.clientX - f.x) * 0.5, f.tilt + (e.clientY - f.y) * 0.4);
          }}
          onPointerUp={() => (from.current = null)}
          onPointerCancel={() => (from.current = null)}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "23em" } as CSSProperties}>
          <p>On the sheet each line from side to side has the length 1. On the ring</p>
          <p className="ripples__measured">
            around the hole: <b>{measured?.k === k ? measured.hole : "…"}</b>
            <br />
            around the tube: <b>{measured?.k === k ? measured.tube : "…"}</b>
          </p>
          <p>{SAYS[k]}</p>
        </div>
      </div>
    </>
  );
}
