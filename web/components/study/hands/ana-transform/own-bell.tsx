"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { Say, W } from "../ana-fourier/parts";
import { after } from "./bells";

const own = kept({ a: 10, w: 7, k: 1 });
const XS = Array.from({ length: 481 }, (_, i) => (i / 480) * 7 - 3.5);
const NAMES = ["f", "Tf", "TTf", "TTTf", "TTTTf"];

/** The reader's own bell, and the transform applied up to four times. */
export default function OwnBell() {
  const { a, w, k } = own.use();
  const b = { a: a / 10, w: w / 10 };
  const d = (f: (x: number) => number) => `M${XS.map((x) => `${(230 + x * 61.7).toFixed(1)} ${(140 - f(x) * 62).toFixed(1)}`).join("L")}`;
  const flat = b.a === 0;
  const stays = flat && b.w === 1;
  const wide = b.w > 1 ? "narrower and higher" : b.w < 1 ? "wider and lower" : "as wide and as high as before";
  return (
    <>
      <p>
        Your function is a bell with its top at <Scrub value={a} min={-20} max={20} px={8} label="Place of the bell" show={(v) => dec(v / 10, 1)} on={(v) => own.set({ a: v })} /> and the width <Scrub value={w} min={4} max={20} px={12} label="Width of the bell" show={(v) => dec(v / 10, 1)} on={(v) => own.set({ w: v })} />. Apply the operation <i>T</i> to it.
      </p>
      <Choose names={NAMES} at={k} on={(i) => own.set({ k: i })} label="How many times" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} 280`} className="art art--square" role="img" aria-label={`The function after ${k} transforms`}>
          <path className="axis" d={`M14 140H${W - 14}M230 14V266`} />
          {k > 0 && <path className="wv-old" d={d((x) => after(0, b, x)[0])} />}
          {k % 2 === 1 && !flat && <path className="wv-edge" d={d((x) => Math.hypot(...after(k, b, x))) + d((x) => -Math.hypot(...after(k, b, x)))} />}
          {k % 2 === 1 && !flat && <path className="wv-s" d={d((x) => after(k, b, x)[1])} />}
          <path className="wv-t" d={d((x) => after(k, b, x)[0])} />
          <text x={222} y={160}>
            0
          </text>
        </svg>
        <Say tall="11em">
          <p className="big">
            {stays
              ? "This bell stays as it is, every time."
              : k === 0
                ? "This is your function."
                : k === 2
                  ? flat
                    ? "It is back already, for it is its own mirror image."
                    : "This is the mirror image."
                  : k === 4
                    ? "Your function is back."
                    : flat
                      ? `A bell again, ${wide}.`
                      : "Not a bell any more, but complex numbers that turn."}
          </p>
          <p>
            {k % 2 === 0 || stays
              ? k === 2 && !flat
                ? "Two more steps will mirror it once again."
                : ""
              : flat
                ? "Move the bell away from 0 and look again."
                : `The sizes are those of a bell round 0, ${wide}. The farther your bell stands from 0, the faster the values turn.${k === 3 ? " They turn the other way than after the first time." : ""}`}
          </p>
        </Say>
      </div>
      <p className="lab">
        {k > 0 ? "Light: your function. " : ""}Green: {k % 2 && !flat ? "the real part. Orange: the imaginary part. Dotted: the size and its negative." : "the function now."}
      </p>
    </>
  );
}
