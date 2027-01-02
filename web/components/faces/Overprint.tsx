"use client";

import Link from "next/link";
import { useRef, useState, type CSSProperties } from "react";
import type { Plate } from "../../lib/faces/data";
import { useData } from "./parts";
import "./overprint.css";

const INKS = ["yellow", "pink", "blue"];
/** Where each ink goes when the print is pulled: the first two apart, the third across. */
const goes = (k: number, [x, y]: [number, number]) => [
  [-x, -y],
  [x, y],
  [y * 0.6, -x * 0.6],
][k];
const START: [number, number] = [5, 3];
const most = (v: number) => Math.max(-60, Math.min(60, v));

/** Three figures printed over each other, one in each ink. A pull takes them apart, a press prints the next three. */
export default function Overprint() {
  const prints = useData<Plate[][]>("overprint");
  const [i, turn] = useState(0);
  const [off, pull] = useState(START);
  const held = useRef<{ id: number; x: number; y: number; off: [number, number]; moved: boolean } | null>(null);
  if (!prints?.length) return null;
  const next = () => {
    turn((i + 1) % prints.length);
    pull(START);
  };
  return (
    <div className="overprint">
      <button
        type="button"
        className="overprint__sheet"
        aria-label={`${prints[i].map((p) => p.title).join("; ")}. The arrow keys pull the three figures apart, Enter prints the next three.`}
        onPointerDown={(e) => {
          if (held.current || e.button !== 0) return;
          held.current = { id: e.pointerId, x: e.clientX, y: e.clientY, off, moved: false };
          e.currentTarget.setPointerCapture(e.pointerId);
        }}
        onPointerMove={(e) => {
          const h = held.current;
          if (e.pointerId !== h?.id) return;
          const [dx, dy] = [e.clientX - h.x, e.clientY - h.y];
          h.moved ||= Math.hypot(dx, dy) > 5;
          const side = e.currentTarget.clientHeight / 100;
          if (h.moved) pull([most(h.off[0] + dx / side), most(h.off[1] + dy / side)]);
        }}
        onPointerCancel={(e) => e.pointerId === held.current?.id && (held.current = null)}
        onClick={() => {
          const moved = held.current?.moved;
          held.current = null;
          if (!moved) next();
        }}
        onLostPointerCapture={(e) => {
          // The click, if there is one, comes first or right after.
          const h = held.current;
          if (e.pointerId === h?.id) setTimeout(() => held.current === h && (held.current = null));
        }}
        onKeyDown={(e) => {
          const by = { ArrowLeft: [-4, 0], ArrowRight: [4, 0], ArrowUp: [0, -4], ArrowDown: [0, 4] }[e.key];
          if (!by || e.altKey || e.ctrlKey || e.metaKey) return;
          e.preventDefault();
          pull([most(off[0] + by[0]), most(off[1] + by[1])]);
        }}
      >
        {prints[i].map((p, k) => {
          const [x, y] = goes(k, off);
          return <svg key={`${i} ${k}`} data-ink={INKS[k]} viewBox={p.box} aria-hidden="true" style={{ "--x": x, "--y": y } as CSSProperties} dangerouslySetInnerHTML={{ __html: p.svg }} />;
        })}
      </button>
      <ul>
        {prints[i].map((p, k) => (
          <li key={k}>
            <Link href={`/read/${p.reading}`} prefetch={false} data-ink={INKS[k]}>
              {p.title}
            </Link>
          </li>
        ))}
      </ul>
    </div>
  );
}
