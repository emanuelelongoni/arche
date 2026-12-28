"use client";

import { useRef, useSyncExternalStore, type KeyboardEvent, type PointerEvent, type ReactNode, type RefObject } from "react";
import { clamp, gcd } from "./numbers";

const ARROWS: Record<string, number> = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 };
/** Arrow keys as steps up and down, and whether it was one of the two upright ones. */
const arrows = (step: (d: number, upright: boolean) => void) => (e: KeyboardEvent) => {
  const d = ARROWS[e.key];
  if (!d) return;
  e.preventDefault();
  step(d, e.key === "ArrowUp" || e.key === "ArrowDown");
};

/** A number in a sentence that can be taken in hand: dragged sideways, or changed with the arrow keys. A screen reader says what is shown, if that is a text. */
export function Scrub({ value, min, max, step = 1, px = 14, label, show = signed, on }: { value: number; min: number; max: number; step?: number; px?: number; label: string; show?: (v: number) => ReactNode; on: (v: number) => void }) {
  const from = useRef<{ x: number; v: number } | null>(null);
  const put = (v: number) => {
    const n = clamp(Math.round(v / step) * step, min, max);
    if (n !== value) on(n);
  };
  const end = () => (from.current = null);
  const shown = show(value);
  return (
    <span
      className="scrub"
      role="slider"
      tabIndex={0}
      aria-label={label}
      aria-valuemin={min}
      aria-valuemax={max}
      aria-valuenow={value}
      aria-valuetext={typeof shown === "string" ? shown : undefined}
      onPointerDown={(e) => {
        from.current = { x: e.clientX, v: value };
        e.currentTarget.setPointerCapture(e.pointerId);
        e.preventDefault();
        e.currentTarget.focus({ preventScroll: true });
      }}
      onPointerMove={(e) => from.current && put(from.current.v + ((e.clientX - from.current.x) / px) * step)}
      onPointerUp={end}
      onPointerCancel={end}
      onKeyDown={arrows((d) => put(value + d * step))}
    >
      {shown}
    </span>
  );
}

/** Where an event is, in the measures of the drawing. */
export const place = (svg: SVGSVGElement, e: { clientX: number; clientY: number }) => new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM()!.inverse());

/** A point of a drawing that can be dragged, or moved with the arrow keys. `says` tells in words where it is, if one number does not, and `min` and `max` bound that number. The drawing must be a group, not an image: an image hides what is in it from a screen reader. */
export function Grip({ svg, x, y, now, min, max, says, kind, label, move, nudge }: { svg: RefObject<SVGSVGElement | null>; x: number; y: number; now: number; min?: number; max?: number; says?: string; kind: "a" | "b"; label: string; move: (x: number, y: number) => void; nudge: (d: number, upright: boolean) => void }) {
  const held = useRef(false);
  const end = () => (held.current = false);
  return (
    <g
      className="grab"
      transform={`translate(${x} ${y})`}
      role="slider"
      tabIndex={0}
      aria-label={label}
      aria-valuemin={min ?? Math.min(0, now)}
      aria-valuemax={max ?? Math.max(100, now)}
      aria-valuenow={now}
      aria-valuetext={says}
      onPointerDown={(e: PointerEvent<SVGGElement>) => {
        held.current = true;
        e.currentTarget.setPointerCapture(e.pointerId);
        e.preventDefault();
      }}
      onPointerMove={(e) => {
        if (!held.current) return;
        const p = place(svg.current!, e);
        move(p.x, p.y);
      }}
      onPointerUp={end}
      onPointerCancel={end}
      onKeyDown={arrows(nudge)}
    >
      <circle r={22} className="hit" />
      <circle r={9} className={`dot-${kind}`} />
    </g>
  );
}

/** One choice of a few, side by side. */
export function Choose({ names, at, on, label }: { names: ReactNode[]; at: number; on: (i: number) => void; label: string }) {
  return (
    <div className="choose" role="group" aria-label={label}>
      {names.map((n, i) => (
        <button key={i} type="button" aria-pressed={i === at} onClick={() => on(i)}>
          {n}
        </button>
      ))}
    </div>
  );
}

export const signed = (v: number) => (v < 0 ? "−" : "") + Math.abs(v);

/** A number of halves, quarters, … as a whole number and a fraction. */
export function Mixed({ v }: { v: number }) {
  const whole = Math.floor(Math.abs(v));
  let n = Math.abs(v) - whole;
  let d = 1;
  while (n % 1 && d < 4096) [n, d] = [n * 2, d * 2];
  return (
    <>
      {v < 0 && "−"}
      {(whole > 0 || !n) && whole}
      {n > 0 && (
        <span className="fr">
          <sup>{n}</sup>⁄<sub>{d}</sub>
        </span>
      )}
    </>
  );
}

/** What the reader has chosen, kept while the page is open, so that several parts of a reading can speak of the same example. */
export function kept<T extends object>(first: T) {
  let now = first;
  const listeners = new Set<() => void>();
  const on = (l: () => void) => {
    listeners.add(l);
    return () => void listeners.delete(l);
  };
  return {
    now: () => now,
    set: (change: Partial<T>) => {
      now = { ...now, ...change };
      listeners.forEach((l) => l());
    },
    use: () =>
      useSyncExternalStore(
        on,
        () => now,
        () => first,
      ),
  };
}

/** A fraction in lowest terms. */
export function Frac({ n, d }: { n: number; d: number }) {
  const g = gcd(n, d) * Math.sign(d);
  const [p, q] = [n / g, d / g];
  if (q === 1) return <>{signed(p)}</>;
  return (
    <>
      {p < 0 && "−"}
      <span className="fr">
        <sup>{Math.abs(p)}</sup>⁄<sub>{q}</sub>
      </span>
    </>
  );
}
