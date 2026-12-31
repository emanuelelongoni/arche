"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Said, graph, round } from "../ana-shared/plot";
import { near, wave } from "./zigzags";

const [L, R] = [30, 430];
const X = (x: number) => L + x * (R - L);
const Y = (v: number) => 330 - 290 * v;

/** The reader's smooth curve in a ribbon, and a zigzag laid over it that is low and steep at once. */
export default function Zigzag() {
  const [[a, b], setCurve] = useState([18, 6]);
  const [r, setR] = useState(10);
  const [n, setN] = useState(12);
  const [K, setK] = useState(20);
  const svg = useRef<SVGSVGElement>(null);
  const { f, most } = wave(a / 100, b / 100);
  const w = r / 100;
  const need = Math.floor((100 * (most + n)) / r + 1e-9) + 1;
  const enough = K >= need;
  // A lower bound for the absolute slope of every chord of the sum within one straight piece of the zigzag, which says something only when it is positive, and the numbers that are shown. They are rounded to the
  // safe side, with as many places as it takes to see that the bound is more than n, or more than 0.
  const bound = (r * K) / 100 - most;
  const shown = (places: number) => {
    const u = 10 ** places;
    return { low: Math.floor(bound * u + 1e-7) / u, high: Math.ceil(most * u - 1e-7) / u };
  };
  let places = 2;
  while (places < 6 && bound > 1e-9 && shown(places).low <= (enough ? n : 0)) places++;
  const { low, high } = shown(places);
  const equal = most === 0 && r * K === 100 * n;
  // A fine mesh that contains all corners of the zigzag.
  const mesh = 2 * K * Math.ceil(100 / K);
  const edge = (s: number) => Array.from({ length: 101 }, (_, i) => `${round(X(i / 100))} ${round(Y(f(i / 100) + s * w))}`);
  // The two points that can be pulled lie over one quarter and over one eighth.
  const put = (na: number, nb: number) => setCurve([clamp(Math.round(na), -25, 25), clamp(Math.round(nb), -15, 15)]);
  const [q, e] = [f(0.25), f(0.125)];
  const pull = (which: "q" | "e", v: number) => (which === "q" ? put((v - 0.5) * 100, b) : put(a, (v - 0.5 - (a / 100) * Math.SQRT1_2) * 100));
  return (
    <>
      <p>
        Your curve lies in a ribbon of the half width <Scrub value={r} min={2} max={20} px={12} label="The half width of the ribbon in hundredths" show={(v) => dec(v / 100)} on={setR} />. Lay a zigzag with <i>K</i> ={" "}
        <Scrub value={K} min={1} max={3180} step={K < 60 ? 1 : K < 400 ? 5 : 20} px={6} label="How fine the zigzag is" on={setK} /> teeth over it. It is to be steeper than <i>n</i> = <Scrub value={n} min={1} max={60} px={10} label="The absolute slope that short chords from every point must exceed" on={setN} /> near every point.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 360" className="art art--square" role="group" aria-label="A smooth curve, the ribbon around it, and the sum of the curve and the zigzag">
          <path className="rl-wash" d={`M${[...edge(1), ...edge(-1).reverse()].join("L")}Z`} />
          <path className="rl-pale" d={graph(f, X, Y, 0, 1, 100)} />
          <path className="rl-a" style={{ strokeWidth: K > 150 ? 0.6 : 1.8 }} d={"M" + Array.from({ length: mesh + 1 }, (_, i) => i / mesh).map((x) => `${round(X(x))} ${round(Y(f(x) + w * near(K * x)))}`).join("L")} />
          <Grip svg={svg} x={X(0.25)} y={Y(q)} now={Math.round(q * 100)} min={25} max={75} says={dec(q)} kind="b" label="The height of your curve at one quarter" move={(_, y) => pull("q", (330 - y) / 290)} nudge={(d) => put(a + d, b)} />
          <Grip svg={svg} x={X(0.125)} y={Y(e)} now={b} min={-15} max={15} says={`about ${e.toFixed(4)}`} kind="b" label="The height of your curve at one eighth" move={(_, y) => pull("e", (330 - y) / 290)} nudge={(d) => put(a, b + d)} />
        </svg>
        <Said tall="13em">
          <p className="big">{enough ? `Steeper than ${n} near every point, and still inside the ribbon.` : equal ? `The bound equals ${n}. It must exceed ${n}.` : "Not steep enough to be sure."}</p>
          <p>
            The slopes of your curve have absolute values up to {dec(high, places)}. The zigzag has the slope {dec((r * K) / 100)}, up or down. {low > 0 ? `So from every point there are chords of the sum, as short as you like, whose slope has an absolute value of at least ${dec(low, places)}.` : "Your curve could still make up for it."}
          </p>
          <p>{enough ? "However narrow the ribbon is, and however steep you want it, a finer zigzag will do." : `With ${need} teeth it is enough.`}</p>
        </Said>
      </div>
    </>
  );
}
