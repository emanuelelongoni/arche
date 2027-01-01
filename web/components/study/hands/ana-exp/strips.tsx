"use client";

import { useRef, useState } from "react";
import { place, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { round, Said } from "../ana-shared/plot";
import { marks } from "./growing";
import "./growing.css";

const [W, UNIT, X0] = [1000, 900, 50]; // UNIT is the way from 1 to 10
const L = (n: number) => Math.log10(n) * UNIT;
const MARKS = marks();
const [DOWN, UP] = [118, 116]; // the edge at which the strips meet

/** One strip: its marks point to the common edge. */
function Strip({ up }: { up?: boolean }) {
  const d = up ? -1 : 1;
  const y = up ? UP : DOWN;
  return (
    <>
      <rect className="gr-strip" x={X0 - 34} y={up ? y - 78 : y} width={UNIT + 68} height={78} rx={8} />
      <path className="gr-mark" d={MARKS.map(({ n, size }) => (n > 5 && size === 0 && Math.round(n * 10) % 2 ? "" : `M${round(X0 + L(n))} ${y}v${d * (size === 2 ? 28 : size === 1 ? 19 : 11)}`)).join("")} />
      {MARKS.filter((m) => m.size === 2).map(({ n }) => (
        <text key={n} className="gr-num" x={round(X0 + L(n))} y={y + d * 40 + (up ? 0 : 14)}>
          {n}
        </text>
      ))}
    </>
  );
}

/** Two strips with the same marks. The upper one is pushed: then every number stands above its product with one factor. */
export default function Strips() {
  const [a, push] = useState(2); // the lower number under the upper 1, in tenths from 1 to 10
  const [b, look] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const from = useRef<{ x: number; a: number } | null>(null);
  const to = (v: number) => {
    const n = clamp(Math.round(v * 10) / 10, 1, 10);
    if (n !== a) push(n);
  };
  const end = () => (from.current = null);
  const plain = (v: number) => (Number.isInteger(v) ? String(v) : dec(v, Math.abs(v * 10 - Math.round(v * 10)) < 1e-9 ? 1 : 2));
  const over = a * b > 10 + 1e-9;
  const seen = X0 + L(a) + L(b);
  return (
    <>
      <p>
        Push the upper strip. Then look below its <Scrub value={b} min={1} max={10} step={0.5} px={16} label="Where to look on the upper strip" show={plain} on={look} />.
      </p>
      <svg ref={svg} viewBox={`0 0 ${W} 236`} className="art art--square gr-wide" role="group" aria-label="Two strips with the same marks">
        <Strip />
        <g
          className="gr-hold"
          transform={`translate(${round(L(a))} 0)`}
          role="slider"
          tabIndex={0}
          aria-label="The upper strip"
          aria-valuemin={1}
          aria-valuemax={10}
          aria-valuenow={a}
          aria-valuetext={`its 1 stands above ${plain(a)}`}
          onPointerDown={(e) => {
            from.current = { x: place(svg.current!, e).x, a };
            e.currentTarget.setPointerCapture(e.pointerId);
            e.preventDefault();
          }}
          onPointerMove={(e) => from.current && to(10 ** (Math.log10(from.current.a) + (place(svg.current!, e).x - from.current.x) / UNIT))}
          onPointerUp={end}
          onPointerCancel={end}
          onKeyDown={(e) => {
            const d = { ArrowRight: 0.1, ArrowUp: 0.1, ArrowLeft: -0.1, ArrowDown: -0.1 }[e.key];
            if (!d) return;
            e.preventDefault();
            to(a + d);
          }}
        >
          <Strip up />
        </g>
        <path className="gr-pair" d={`M${round(X0 + L(a))} ${UP - 32}V${DOWN + 32}`} />
        {!over && <path className="gr-pair" d={`M${round(seen)} ${UP - 32}V${DOWN + 32}`} />}
      </svg>
      <Said tall="5.4em">
        <p className="big">
          {plain(a)} · {plain(b)} = {plain(a * b)}
        </p>
        <p>
          {over
            ? `The ${plain(b)} of the upper strip stands beyond the end. There the lower strip would show ${plain(a * b)}. People read the place of ${plain((a * b) / 10)} instead and remembered the factor ten.`
            : a === 1
              ? "The strips lie exactly above each other: they multiply by 1."
              : `The way from 1 to ${plain(a)} on the lower strip and the way from 1 to ${plain(b)} on the upper strip make together the way from 1 to ${plain(a * b)}.`}
        </p>
      </Said>
    </>
  );
}
