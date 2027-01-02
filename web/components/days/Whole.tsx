"use client";

import { useEffect, useLayoutEffect, useRef, useState } from "react";
import { BREAKS, flight, project, STEPS, cell, TRUE_VIEW, type View } from "../../lib/days/stairs";
import { Stage, type PostProps } from "./Stage";

const TOP = "#FFE3C8";
const TOP_LAST = "#FFF3E2";
const FRONT = "#E4674F"; // faces the left of the picture
const SIDE = "#A8324F"; // faces the right, away from the sun
const DEEP = 14;
const WALKERS = 5;
/** How far one may walk round it, as an angle. */
const FAR = 0.62;
/** The middle of the staircase, on the round where most of it is drawn. */
const MIDDLE = [6.4, 5.4, 4.5] as const;

const f = (n: number) => n.toFixed(2);

/** The whole picture for one moment. */
function scene(view: View, from: number, time: number, wide: boolean) {
  const at = (x: number, y: number, z: number) => project(x, y, z, view).map(f).join(" ");
  const quad = (fill: string, ...p: [number, number, number][]) => `<path d="M${p.map((q) => at(...q)).join("L")}Z" fill="${fill}" stroke="${fill}" stroke-width=".012"/>`;
  const cells = flight(from);
  // Each walker is on its way from one step to the next. At the end of the flight it begins again.
  const folk = Array.from({ length: WALKERS }, (_, i) => {
    // Counted from the break, so that nobody jumps when it is moved: seen from the front, all stay where they are.
    const s = (((time + (i * STEPS) / WALKERS - from) % STEPS) + STEPS) % STEPS;
    const n = Math.floor(s);
    const a = cells[n];
    const b = cell(a.n + 1);
    // A step is made in the second half of the time, with the foot first up and then forward.
    const u = Math.max(0, (s - n - 0.25) / 0.75);
    const go = u * u * (3 - 2 * u);
    const up = Math.min(1, u * 1.6);
    return { x: a.x + (b.x - a.x) * go + 0.5, y: a.y + (b.y - a.y) * go + 0.5, z: a.z + (b.z - a.z) * up, on: n, sway: Math.sin(s * Math.PI * 2) };
  });
  const order = cells.map((c, i) => ({ c, i })).sort((p, q) => p.c.x + p.c.y - q.c.x - q.c.y);
  let out = "";
  const drawn = new Set<number>();
  for (const { c, i } of order) {
    const { x, y, z } = c;
    out += quad(FRONT, [x, y + 1, z], [x + 1, y + 1, z], [x + 1, y + 1, z - DEEP], [x, y + 1, z - DEEP]);
    out += quad(SIDE, [x + 1, y, z], [x + 1, y + 1, z], [x + 1, y + 1, z - DEEP], [x + 1, y, z - DEEP]);
    out += quad(c.n % STEPS === 0 ? TOP_LAST : TOP, [x, y, z], [x + 1, y, z], [x + 1, y + 1, z], [x, y + 1, z]);
    // A lighter edge where the sun catches the step.
    out += `<path d="M${at(x, y + 1, z)}L${at(x + 1, y + 1, z)}L${at(x + 1, y, z)}" fill="none" stroke="#FFF6EA" stroke-width=".022" stroke-linejoin="round"/>`;
    // Windows, on some of the outer walls.
    const once = ((c.n % STEPS) + STEPS) % STEPS;
    if (once >= 7 && once <= 10) for (const [k, d] of [[0, 1.5], [1, 3.4]]) if ((once + k) % 2) out += arch(at, (u, w) => [x + 1, y + 1 - u, z - d + w], "#5E1C3B");
    if (once >= 11 && once <= 14) for (const [k, d] of [[0, 1.7], [1, 3.3]]) if ((once + k) % 2 === 0) out += arch(at, (u, w) => [x + u, y + 1, z - d + w], "#8E2A3F");
    drawn.add(i);
    // Whoever stands between two steps is drawn when both are there.
    for (const w of folk) if ((w.on === i || (w.on + 1) % STEPS === i) && drawn.has(w.on) && (w.on === STEPS - 1 || drawn.has(w.on + 1))) out += walker(at, w, view);
  }
  const r = wide ? 5.4 : 0;
  return out + `<g fill="none" stroke="#234B63" stroke-width=".035" stroke-linecap="round" opacity=".75">${[[-3.6 - r * 0.4, -1.9, 0.2], [-3.05 - r * 0.4, -2.2, 0.15], [2.9, -2.1, 0.15]].map(([a, b, s]) => `<path d="M${f(a - s)} ${f(b - s * 0.4)}Q${f(a - s * 0.4)} ${f(b - s * 0.7)} ${f(a)} ${f(b)}Q${f(a + s * 0.4)} ${f(b - s * 0.7)} ${f(a + s)} ${f(b - s * 0.4)}"/>`).join("")}</g>`;
}
function arch(at: (x: number, y: number, z: number) => string, on: (u: number, w: number) => [number, number, number], fill: string) {
  const p = [[0.34, 0], [0.34, 0.5], ...Array.from({ length: 9 }, (_, i) => [0.5 - 0.16 * Math.cos((i * Math.PI) / 8), 0.5 + 0.16 * Math.sin((i * Math.PI) / 8)]), [0.66, 0.5], [0.66, 0]];
  return `<path d="M${p.map(([u, w]) => at(...on(u, w))).join("L")}Z" fill="${fill}"/>`;
}
function walker(at: (x: number, y: number, z: number) => string, w: { x: number; y: number; z: number; sway: number }, view: View) {
  const [X, Y] = project(w.x, w.y, w.z, view);
  const s = w.sway * 0.03;
  return (
    `<path d="M${at(w.x - 0.08, w.y + 0.12, w.z)}L${at(w.x + 0.4, w.y - 0.32, w.z)}L${at(w.x + 0.46, w.y - 0.2, w.z)}L${at(w.x + 0.08, w.y + 0.2, w.z)}Z" fill="#C9836F" opacity=".55"/>` +
    `<path d="M${f(X - 0.17)} ${f(Y + 0.02)}Q${f(X - 0.13 + s)} ${f(Y - 0.5)} ${f(X + s)} ${f(Y - 0.62)}Q${f(X + 0.13 + s)} ${f(Y - 0.5)} ${f(X + 0.17)} ${f(Y + 0.02)}Q${f(X)} ${f(Y + 0.1)} ${f(X - 0.17)} ${f(Y + 0.02)}Z" fill="#17394F"/>` +
    `<circle cx="${f(X + s)}" cy="${f(Y - 0.68)}" r=".105" fill="#17394F"/>`
  );
}

export default function Whole({ post }: PostProps) {
  const svg = useRef<SVGSVGElement>(null);
  const world = useRef<SVGGElement>(null);
  const [turn, setTurn] = useState(0);
  const [where, setWhere] = useState(0);
  const now = useRef({ turn: 0, shown: 0, from: BREAKS[0], time: 0.6 });
  now.current.turn = turn;
  now.current.from = BREAKS[where];

  // A layout effect, since only its clean-up comes before the elements leave the page.
  useLayoutEffect(() => {
    const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
    let frame = 0;
    let last = 0;
    let seen = true;
    const draw = (t: number) => {
      const s = now.current;
      const dt = Math.min(0.05, (t - last) / 1000 || 0);
      last = t;
      if (!still) s.time += dt * 0.62;
      const rest = s.turn - s.shown;
      s.shown = still || Math.abs(rest) < 0.0005 ? s.turn : s.shown + rest * Math.min(1, dt * 9);
      const wide = svg.current!.clientWidth > 820;
      const view = { turn: TRUE_VIEW.turn + s.shown, lift: TRUE_VIEW.lift + Math.abs(s.shown) * 0.12 };
      // The middle of the figure stays where it is while one walks round it.
      const [cx, cy] = project(...MIDDLE, view);
      const [tx, ty] = project(...MIDDLE, TRUE_VIEW);
      world.current!.setAttribute("transform", `translate(${f(tx - cx + (wide ? 0.75 : 0))} ${f(ty - cy - (wide ? 1.15 : 0.35))})`);
      world.current!.innerHTML = scene(view, s.from, s.time, wide);
      if (seen && !still) frame = requestAnimationFrame(draw);
    };
    const kick = () => (cancelAnimationFrame(frame), (last = performance.now()), (frame = requestAnimationFrame(draw)));
    const watch = new IntersectionObserver(([e]) => ((seen = e.isIntersecting), seen && kick()));
    watch.observe(svg.current!);
    const again = () => still && kick();
    svg.current!.addEventListener("again", again);
    kick();
    return () => (cancelAnimationFrame(frame), watch.disconnect());
  }, []);
  // Without motion the picture is drawn only when something has changed.
  useEffect(() => void svg.current?.dispatchEvent(new Event("again")), [turn, where]);

  const grab = useRef<{ x: number; turn: number } | null>(null);
  const to = (v: number) => setTurn(Math.max(-FAR, Math.min(FAR, Math.abs(v) < 0.02 ? 0 : v)));
  return (
    <Stage
      post={post}
      art={
        <svg
          ref={svg}
          viewBox="-6.2 -4.1 12.6 9.6"
          preserveAspectRatio="xMidYMid slice"
          role="img"
          aria-label="A square staircase on a tower. Small figures climb it for ever, and each step is higher than the one before, also the first after the last."
          onPointerDown={(e) => {
            grab.current = { x: e.clientX, turn };
            e.currentTarget.setPointerCapture(e.pointerId);
          }}
          onPointerMove={(e) => grab.current && to(grab.current.turn - (e.clientX - grab.current.x) * 0.0035)}
          onPointerUp={() => (grab.current = null)}
          onPointerCancel={() => (grab.current = null)}
        >
          <circle cx="4.9" cy="-1.55" r=".52" fill="#FFF3DC" opacity=".9" />
          <g ref={world} />
          <rect x="-40" y="1.9" width="80" height="14" fill="url(#mist)" pointerEvents="none" />
          <defs>
            <linearGradient id="mist" x1="0" x2="0" y1="0" y2="1">
              <stop offset="0" stopColor="#F3E6D2" stopOpacity="0" />
              <stop offset=".3" stopColor="#F3E6D2" stopOpacity=".92" />
              <stop offset="1" stopColor="#F3E6D2" />
            </linearGradient>
          </defs>
        </svg>
      }
    >
      <div className="stage__slide">
        <label htmlFor="round-it">Walk round it</label>
        <input id="round-it" type="range" min={-FAR} max={FAR} step="0.01" value={turn} onChange={(e) => to(+e.target.value)} />
      </div>
      <p className="stage__told" role="status">
        {turn === 0 ? "" : `It is an ordinary staircase with a gap. Where it seems to close, it is ${STEPS} steps too high.`}
      </p>
      <div className="stage__acts">
        {turn !== 0 && (
          <>
            <button type="button" onClick={() => setWhere((where + 1) % BREAKS.length)}>
              Break it somewhere else
            </button>
            <button type="button" onClick={() => setTurn(0)}>
              Close it
            </button>
          </>
        )}
      </div>
    </Stage>
  );
}
