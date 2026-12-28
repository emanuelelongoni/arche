"use client";

import { useRef, useState } from "react";
import { Choose, kept } from "../kit";
import { dec } from "../numbers";
import { One, Pull, Say, back, graph, scale, through } from "../ana-ends/draw";
import { PARTS, height, left, lowest, share, silent } from "./string";

/** Where the reader plucks the string, in sixtieths. */
const own = kept({ a: 20 });
const X = scale(0, 1, 30, 570);
const PX = back(0, 1, 30, 570);
const part = (k: number) => lowest(k).join("/");
const at = (k: number) => (k === 30 ? "in the middle" : `at ${part(k)}`);

function Run() {
  const { a } = own.use();
  const [t, set] = useState(0.3);
  const svg = useRef<SVGSVGElement>(null);
  const s = a / PARTS;
  const Y = scale(-1, 1, 240, 40);
  // Straight between the places where one of the two running shapes has a corner.
  const bends = [0, 1, ...[-3, -2, -1, 0, 1, 2, 3].flatMap((k) => [2 * k + s - t, 2 * k + s + t, 2 * k - s - t, 2 * k - s + t, k - t, k + t])].filter((x) => x >= 0 && x <= 1).sort((p, q) => p - q);
  const now = through(bends.map((x) => [X(x), Y(height(s, x, t))]));
  const round = t % 2;
  const turned = Math.abs(round - 1) < 1e-9;
  return (
    <>
      <p>Pluck the string where you like. Then let the time run, slowly.</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 280" className="art" role="group" aria-label={`The string at the time ${dec(t)}`}>
          <path className="axis" d="M30 140H570" />
          <path className="pl-dots" d={through([[30, 140], [X(s), 40], [570, 140]])} />
          <path className="pl-a" d={now} />
          <One svg={svg} along="x" x={X(s)} y={40} v={a} lo={3} hi={57} step={1} to={(p) => PX(p) * PARTS} kind="b" label="Where the string is plucked, in sixtieths" on={(v) => own.set({ a: v })} />
        </svg>
        <Say tall="12em">
          <p className="big">{turned ? "Mirrored, and upside down." : round < 1e-9 ? (t ? "The start is there again." : "Now it is let go.") : `At the time ${dec(t)} your corner has split in two.`}</p>
          <p>
            {turned
              ? `Your peak at ${dec(s)} is now a valley at ${dec(1 - s)}. At the time 2 the start is there again.`
              : round < 1e-9
                ? `The peak is at ${dec(s)}. One corner runs to the left and one to the right, and each is turned round at its wall.`
                : `The place ${dec(s)} is at the height ${dec(height(s, s, t))}. At the time 1 the string will be your shape turned upside down, with its valley at ${dec(1 - s)}.`}
          </p>
        </Say>
      </div>
      <Pull name="The time" says={`time ${dec(t)}`} value={t} min={0} max={4} step={0.01} on={set} />
    </>
  );
}

const N = 12;
const PLACES = [
  { name: "both in the middle", a: 30, b: 30 },
  { name: "a third and two thirds", a: 20, b: 40 },
  { name: "near the end, then the middle", a: 6, b: 30 },
];
function Finger() {
  const { a } = own.use();
  const [b, touch] = useState(30);
  const svg = useRef<SVGSVGElement>(null);
  const shares = Array.from({ length: N }, (_, i) => Math.abs(share(i + 1, a)));
  const top = Math.max(...shares);
  // The shares fall like 1/n². Their roots are drawn, so that high tones can still be seen.
  const H = (v: number) => Math.sqrt(v / top) * 120;
  const stay = left(a, b, N);
  const [q, none] = [lowest(b)[1], silent(a, b)];
  return (
    <>
      <p>Pluck at the ring, touch at the full point. Below stand the first twelve tones that your pluck starts.</p>
      <Choose names={PLACES.map((p) => p.name)} at={PLACES.findIndex((p) => p.a === a && p.b === b)} on={(i) => (own.set({ a: PLACES[i].a }), touch(PLACES[i].b))} label="Two places to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 330" className="art" role="group" aria-label={none ? "Silence" : `The tones ${stay.join(", ")} are left`}>
          <path className="axis" d="M30 120H570" />
          <path className="pl-a" d={through([[30, 120], [X(a / PARTS), 34], [570, 120]])} />
          <One svg={svg} along="x" x={X(a / PARTS)} y={34} v={a} lo={3} hi={57} step={1} to={(p) => PX(p) * PARTS} kind="b" label="Where the string is plucked, in sixtieths" on={(v) => own.set({ a: v })} />
          <One svg={svg} along="x" x={X(b / PARTS)} y={120} v={b} lo={3} hi={57} step={1} to={(p) => PX(p) * PARTS} kind="a" label="Where the finger touches, in sixtieths" on={touch} />
          {shares.map((v, i) => {
            const x = X((i + 0.5) / N);
            const h = Math.max(H(v), 1.5);
            return (
              <g key={i}>
                <rect x={(x - 14).toFixed(1)} y={(296 - h).toFixed(1)} width={28} height={h.toFixed(1)} className={stay.includes(i + 1) ? "bar" : "pl-faint"} />
                <text x={x.toFixed(1)} y={322}>
                  {i + 1}
                </text>
              </g>
            );
          })}
        </svg>
        <Say tall="14em">
          <p className="big">{none ? "Silence." : `The lowest tone left is number ${q}.`}</p>
          <p>
            You pluck {at(a)} and touch {at(b)}.{" "}
            {none
              ? `Only the tones ${q}, ${2 * q}, ${3 * q}, … stand still under your finger, and the pluck has started none of them.`
              : `The tones ${q}, ${2 * q}, ${3 * q}, … stand still under your finger. ${lowest(a)[1] <= N ? `The pluck starts every tone but ${lowest(a)[1]}, ${2 * lowest(a)[1]}, ${3 * lowest(a)[1]}, …` : "The pluck starts all of the first twelve."}`}
          </p>
          <p>{q > N && !none ? "All twelve bars are pale. What is left lies higher." : "The pale tones are gone. For the bars the roots of the shares are drawn."}</p>
        </Say>
      </div>
    </>
  );
}

/** The reader's own pluck: how it runs (`run`), and what a finger leaves of it (`finger`). */
export default function OwnPluck({ show = "run" }: { show?: "run" | "finger" }) {
  return show === "run" ? <Run /> : <Finger />;
}
