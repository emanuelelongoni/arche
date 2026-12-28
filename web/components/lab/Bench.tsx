"use client";

import { useCallback, useEffect, useRef, useState, type KeyboardEvent, type PointerEvent, type ReactNode } from "react";
import { AXES, NUDGES, SPIN, STEP, attitude, letGo, omega, step, type State } from "../../lib/lab/book";
import { Choose } from "../study/hands/kit";
import { RED, drawBook, expose, onPlate, pinTip, sharp } from "./draw";
import { LETTERS } from "./type";
import "./lab.css";

/** Seconds that fit on the record below the book, after which the bench stops by itself, and between two flashes. */
const SPAN = 14;
const LAST = 60;
const FLASH = 0.085;
/** What moves: it changes sixty times a second, so React does not hold it. */
interface Run {
  s: State;
  t: number;
  marks: number[];
  record: [number, number][];
  ghosts: number[][];
  trail: number[][];
}
const begin = (axis: number, nudge: number): Run => {
  const s = letGo(axis, nudge);
  return { s, t: 0, marks: [], record: [[0, omega(s)[axis] / SPIN]], ghosts: [], trail: [] };
};

/**
 * The bench with the spinning book. It is made once, for the lab and for any reading; `onWait` hears of each waiting time,
 * and `children` stand under the controls.
 */
export function Bench({ axes = true, onWait, onAxis, children }: { axes?: boolean; onWait?: (nudge: number, wait: number) => void; onAxis?: (axis: number) => void; children?: ReactNode }) {
  const [axis, setAxis] = useState(1);
  const [nudge, setNudge] = useState(1);
  const [slow, setSlow] = useState(false);
  const [strobe, setStrobe] = useState(true);
  const [running, setRunning] = useState(false);
  const [marked, setMarked] = useState(0);
  const [wait, setWait] = useState<number | null>(null);
  const stage = useRef<HTMLCanvasElement>(null);
  const trace = useRef<HTMLCanvasElement>(null);
  const clock = useRef<HTMLSpanElement>(null);
  const run = useRef<Run>(null);
  run.current ??= begin(1, 1);
  const eye = useRef({ yaw: 0.55, pitch: 0.28 });
  const pace = useRef(1);
  pace.current = slow ? 0.5 : 1;

  const draw = useCallback(() => {
    const r = run.current!;
    if (!stage.current?.clientWidth || !trace.current) return;
    const size = sharp(stage.current);
    const { g, w, h } = size;
    const k = h / 40;
    const at = [w / 2, h / 2] as const;
    if (strobe) expose(g, size, r.ghosts.map((q, i) => ({ alpha: 0.07 + (0.17 * (i + 1)) / r.ghosts.length, draw: (p) => drawBook(p, q, at, k, axis, eye.current) })));
    g.lineWidth = k * 0.12;
    const trail = r.trail.map((p) => onPlate(p, at, k, eye.current));
    trail.slice(1).forEach((p, i) => {
      g.strokeStyle = `rgba(255,120,100,${((0.55 * (i + 1)) / trail.length).toFixed(3)})`;
      g.beginPath();
      g.moveTo(...trail[i]);
      g.lineTo(...p);
      g.stroke();
    });
    drawBook(g, attitude(r.s), at, k, axis, eye.current);
    record(trace.current, r);
  }, [axis, strobe]);

  const fresh = useCallback((a: number, n: number) => {
    run.current = begin(a, n);
    setRunning(false);
    setMarked(0);
    if (clock.current) clock.current.textContent = "0.0 s";
  }, []);

  useEffect(() => {
    draw();
    const o = new ResizeObserver(draw);
    o.observe(stage.current!);
    return () => o.disconnect();
  }, [draw, nudge]);
  useEffect(() => {
    if (!running) return;
    let last = performance.now();
    let spare = 0;
    let flash = run.current!.t;
    let id = requestAnimationFrame(function frame(now) {
      const r = run.current!;
      // After a pause of the window the book goes on where it was.
      spare += Math.max(0, Math.min(0.1, (now - last) / 1000)) * pace.current;
      last = now;
      for (; spare >= STEP; spare -= STEP) {
        r.s = step(r.s);
        r.t += STEP;
      }
      r.record.push([r.t, omega(r.s)[axis] / SPIN]);
      r.trail.push(pinTip(r.s, axis));
      if (r.trail.length > 170) r.trail.shift();
      if (r.t - flash > FLASH) {
        flash = r.t;
        r.ghosts.push(attitude(r.s));
        if (r.ghosts.length > 5) r.ghosts.shift();
      }
      draw();
      if (clock.current) clock.current.textContent = `${r.t.toFixed(1)} s`;
      if (r.t < LAST) id = requestAnimationFrame(frame);
      else setRunning(false);
    });
    return () => cancelAnimationFrame(id);
  }, [running, draw, axis]);

  const go = () => {
    if (running) return setRunning(false);
    fresh(axis, nudge);
    setRunning(true);
  };
  const over = () => {
    const r = run.current!;
    r.marks.push(r.t);
    setMarked(r.marks.length);
    if (r.marks.length < 2) return;
    const w = Math.round((r.t - r.marks[r.marks.length - 2]) * 100) / 100;
    setWait(w);
    onWait?.(nudge, w);
  };

  const held = useRef<{ x: number; y: number; yaw: number; pitch: number } | null>(null);
  const look = (yaw: number, pitch: number) => {
    eye.current = { yaw, pitch: Math.max(-1.3, Math.min(1.3, pitch)) };
    if (!running) draw();
  };
  const grab = (e: PointerEvent<HTMLCanvasElement>) => {
    held.current = { x: e.clientX, y: e.clientY, ...eye.current };
    e.currentTarget.setPointerCapture(e.pointerId);
  };
  const pull = (e: PointerEvent<HTMLCanvasElement>) => {
    const f = held.current;
    if (f) look(f.yaw + (e.clientX - f.x) / 160, f.pitch + (e.clientY - f.y) / 160);
  };
  const free = () => (held.current = null);
  const keys = (e: KeyboardEvent) => {
    const d = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    if (!d) return;
    e.preventDefault();
    look(eye.current.yaw + d[0] * 0.12, eye.current.pitch + d[1] * 0.12);
  };

  return (
    <div className={`rig ${LETTERS}`}>
      <div>
        <canvas
          ref={stage}
          className="rig__stage"
          role="group"
          tabIndex={0}
          aria-label={`A book in space, with a pin through its ${AXES[axis]} axis. The arrow keys show it from elsewhere.`}
          onPointerDown={grab}
          onPointerMove={pull}
          onPointerUp={free}
          onPointerCancel={free}
          onKeyDown={keys}
        />
        <canvas ref={trace} className="rig__trace" role="img" aria-label="The spin about the pin, as a sensor in the book would record it" />
        <p className="rig__small">Below the book is its spin about the pin, as a sensor inside it would record it, in turns per second. There is no gravity here. Drag the book to see it from elsewhere.</p>
      </div>
      <div className="rig__panel">
        {axes && (
          <div>
            <p className="rig__small">Axis of the pin</p>
            <Choose
              names={[...AXES]}
              at={axis}
              label="Axis of the pin"
              on={(a) => {
                setAxis(a);
                fresh(a, nudge);
                onAxis?.(a);
              }}
            />
          </div>
        )}
        <div>
          <p className="rig__small">Nudge: how far the spin starts off the axis</p>
          <Choose
            names={NUDGES.map((n) => `${n}°`)}
            at={NUDGES.indexOf(nudge)}
            label="Nudge"
            on={(i) => {
              setNudge(NUDGES[i]);
              fresh(axis, NUDGES[i]);
            }}
          />
        </div>
        <div className="rig__row">
          <button type="button" className="rig__go" onClick={go}>
            {running ? "Stop" : "Let go"}
          </button>
          <button type="button" aria-pressed={slow} onClick={() => setSlow(!slow)}>
            Half speed
          </button>
          <button type="button" aria-pressed={strobe} onClick={() => setStrobe(!strobe)}>
            Strobe
          </button>
        </div>
        <div className="rig__read">
          <p>
            <small>time</small>
            <span ref={clock}>0.0 s</span>
          </p>
          <p aria-live="polite">
            <small>last wait</small>
            {wait === null ? "–" : `${wait.toFixed(2)} s`}
          </p>
        </div>
        <div>
          <button type="button" className="rig__hit" disabled={!running || axis !== 1} onClick={over}>
            {axis !== 1 ? "Watch the pin" : marked ? "It turned over again" : "It turned over"}
          </button>
        </div>
        {children}
      </div>
    </div>
  );
}

/** The record of the spin about the pin, on the graticule of an oscilloscope, with the moments the reader marked. */
function record(c: HTMLCanvasElement, { t, record, marks }: Run) {
  const { g, w, h } = sharp(c);
  const from = Math.max(0, t - SPAN + 1);
  const X = (v: number) => ((v - from) / SPAN) * w;
  const Y = (v: number) => h * (0.44 - 0.33 * v);
  const foot = h - 18;
  g.lineWidth = 1;
  g.strokeStyle = "#333336";
  g.beginPath();
  for (let j = Math.ceil(from); j < from + SPAN; j++) {
    g.moveTo(X(j), 0);
    g.lineTo(X(j), foot);
  }
  for (const v of [1, 0, -1]) {
    g.moveTo(0, Y(v));
    g.lineTo(w, Y(v));
  }
  g.stroke();
  g.strokeStyle = RED;
  g.lineWidth = 2;
  g.beginPath();
  for (const m of marks.filter((m) => m > from)) {
    g.moveTo(X(m), 0);
    g.lineTo(X(m), foot);
  }
  g.stroke();
  g.strokeStyle = "#f4f2ed";
  g.lineWidth = 2.2;
  g.lineJoin = "round";
  g.beginPath();
  record.filter(([a]) => a >= from).forEach(([a, b], i) => (i ? g.lineTo(X(a), Y(b)) : g.moveTo(X(a), Y(b))));
  g.stroke();
  g.fillStyle = "#a9a8a4";
  g.font = `13px ${getComputedStyle(c).fontFamily}`;
  for (let j = Math.ceil(from / 2) * 2; j < from + SPAN - 0.4; j += 2) g.fillText(`${j} s`, X(j) + (j > from + 0.2 ? -8 : 0), h - 3);
}
