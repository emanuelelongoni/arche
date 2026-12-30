"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { covers, form } from "./maps";
import "./mapping.css";

const [L, W, BASE, H, MOST] = [60, 520, 270, 230, 0.3];
const x = (u: number) => L + W * u;
/** Three decimals, rounded down, so that the form stays true. */
const down = (t: number) => dec(Math.floor(t * 1000) / 1000, 3);
const y = (t: number) => BASE - (H * Math.min(t, MOST)) / MOST;

/** Each pixel may write down for how long it and which neighbours are darker than ½. The reader collects forms until they cover the strip. */
export default function Forms() {
  const [fades, setFades] = useState(1);
  const [at, setAt] = useState(60);
  const [read, setRead] = useState<number[]>([]);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setAt(clamp(Math.round(v), 0, 100));
  const answer = form(fades > 0, at / 100);
  const forms = read.map((p) => form(fades > 0, p / 100)!);
  const done = covers(forms);
  const least = Math.min(...forms.map((f) => f.until));
  // The region that is at least half bright: between two rays, and for the fading spot only where √x · 2tx/(t² + x²) ≥ ½.
  const edge = (upper: boolean) =>
    Array.from({ length: 101 }, (_, k) => {
      const p = fades ? 0.25 + (0.75 * k) / 100 : k / 100;
      const c = fades ? 2 * Math.sqrt(p) : 2;
      return [p, p * (c + (upper ? 1 : -1) * Math.sqrt(Math.max(c * c - 1, 0)))];
    });
  const bright = [...edge(false), ...edge(true).reverse()];
  return (
    <>
      <p>Choose a pixel and read its form: which neighbours, and how long, are darker than ½.</p>
      <Choose names={["the spot keeps its light", "the spot fades (brightness multiplied by √x)"]} at={fades} on={(i) => (setFades(i), setRead([]))} label="The clip" />
      <svg ref={svg} viewBox="0 0 640 310" className="art maps" role="group" aria-label="Places to the right, times upwards, with the bright region and the forms">
        <defs>
          <clipPath id="maps-forms">
            <rect x={L} y={BASE - H} width={W} height={H} />
          </clipPath>
        </defs>
        <g clipPath="url(#maps-forms)">
          <path className="wash wash--other deep" d={`M${bright.map(([p, t]) => `${x(p).toFixed(1)} ${(BASE - (H * t) / MOST).toFixed(1)}`).join("L")}Z`} />
          {forms.map((f, i) => (
            <rect key={i} className="wash deep" x={x(f.v)} y={y(f.until)} width={W * (f.w - f.v)} height={BASE - y(f.until)} />
          ))}
          {answer && <rect className="mine dash" x={x(answer.v)} y={y(answer.until)} width={W * (answer.w - answer.v)} height={BASE - y(answer.until)} />}
          {done && <path className="walk" d={`M${L} ${y(least)}H${L + W}`} />}
        </g>
        <path className="frame" d={`M${L} ${BASE - H}V${BASE}H${L + W}`} />
        <text x={x(0.55)} y={BASE - H + 26}>brighter than ½</text>
        <text x={L - 22} y={BASE - H + 10}>0.3</text>
        <text x={L - 16} y={BASE + 5}>0</text>
        <Grip svg={svg} x={x(at / 100)} y={BASE} now={at / 100} min={0} max={1} says={`the pixel ${dec(at / 100)}`} kind="a" label="The pixel that is asked" move={(p) => move(((p - L) / W) * 100)} nudge={(d) => move(at + d)} />
      </svg>
      <div className="choose">
        <button type="button" disabled={!answer || read.includes(at)} onClick={() => setRead([...read, at])}>
          Read this form
        </button>
        <button type="button" disabled={!read.length} onClick={() => setRead([])}>
          Begin again
        </button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.4em" } as React.CSSProperties}>
        <p>
          {answer
            ? `The pixel ${dec(at / 100)} answers: the pixels ${answer.v ? `after ${dec(answer.v, 3)}` : "from 0"} ${answer.w < 1 ? `and before ${dec(answer.w)}` : "up to 1"} are darker than ½ ${answer.until >= 1 ? "at all times" : `before the time ${down(answer.until)}`}.`
            : "The pixel 0 has no answer. However few neighbours it names, the spot passes through them just after the time 0."}
        </p>
        <p className="big">{done ? `${forms.length} forms are enough. Before the time ${down(least)} the whole strip is darker than ½.` : `Forms read: ${read.length}. ${fades ? "They do not yet cover the strip." : "They cannot cover the strip, for the pixel 0 has no form."}`}</p>
      </div>
    </>
  );
}
