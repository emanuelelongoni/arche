"use client";

import { useEffect, useRef, useState } from "react";
import type { Entry, Question } from "../../lib/faces/data";
import { Card, onSize, useData } from "./parts";
import "./spiral.css";

const FONT = '500 100px "Newsreader Cut", "Newsreader Fallback", Georgia, serif';
const INKS = ["#8a0022", "#a80034"];
/** A letter is this much of its distance from the middle, and each turn lies this much further in. */
const SIZE = 0.17;
const IN = 0.036;
/** Between two questions, in letters. */
const GAP = 0.9;
const TURN = 2 * Math.PI;

/** Every question of the catalogue on one spiral. It has neither a beginning nor an end: what leaves at the rim comes back in the middle. */
export default function Spiral() {
  const all = useData<Question[]>("spiral");
  const box = useRef<HTMLDivElement>(null);
  const sheet = useRef<HTMLCanvasElement>(null);
  const [card, setCard] = useState<{ entry: Entry; keys: boolean } | null>(null);
  const [under, setUnder] = useState("");

  useEffect(() => {
    if (!all?.length) return;
    let here = true;
    let leave = () => {};
    const start = () => {
      const [room, canvas] = [box.current!, sheet.current!];
      const g = canvas.getContext("2d")!;
      // Letters are as large as their place allows, so each takes the same angle wherever it stands. `at`: that angle, counted along the whole spiral.
      g.font = FONT;
      const wide = new Map<string, number>();
      const width = (c: string) => wide.get(c) ?? wide.set(c, (g.measureText(c).width / 100) * (SIZE / Math.hypot(1, IN))).get(c)!;
      const letters: { c: string; at: number; q: number }[] = [];
      const begins: number[] = [];
      let whole = 0;
      all.forEach(([, title], q) => {
        begins.push(whole);
        for (const c of title) {
          letters.push({ c, at: whole + width(c) / 2, q });
          whole += width(c);
        }
        whole += GAP * SIZE;
      });
      const phone = () => innerWidth < 700;
      let [W, H, rim, dots, phase, asked] = [0, 0, 0, 1, 0, 0];
      const round = (a: number, by: number) => ((a % by) + by) % by;
      /** The first letter at or after a place. */
      const first = (at: number) => {
        let [low, high] = [0, letters.length];
        while (low < high) {
          const mid = (low + high) >> 1;
          if (letters[mid].at < at) low = mid + 1;
          else high = mid;
        }
        return low;
      };
      const paint = () => {
        asked = 0;
        g.setTransform(1, 0, 0, 1, 0, 0);
        g.clearRect(0, 0, canvas.width, canvas.height);
        g.font = FONT;
        g.textAlign = "center";
        const from = round(phase, whole);
        const end = Math.log((rim * SIZE) / 1.6) / IN;
        for (let k = first(from), laps = 0; ; k++) {
          if (k === letters.length) [k, laps] = [0, laps + 1];
          const { c, at, q } = letters[k];
          const u = at + laps * whole - from;
          if (u > end) break;
          if (c === " ") continue;
          const r = rim * Math.exp(-IN * u);
          const turn = u - Math.PI / 2;
          const [x, y] = [W / 2 + r * Math.cos(turn), H / 2 + r * Math.sin(turn)];
          const size = r * SIZE;
          if (x < -size || x > W + size || y < -size || y > H + size) continue;
          const s = (size / 100) * dots;
          const [cos, sin] = [Math.cos(u - IN) * s, Math.sin(u - IN) * s];
          g.setTransform(cos, sin, -sin, cos, x * dots, y * dots);
          g.fillStyle = INKS[q % 2];
          g.fillText(c, 0, 0);
        }
      };
      const draw = () => (asked ||= requestAnimationFrame(paint));
      const lay = () => {
        [W, H] = [room.clientWidth, room.clientHeight];
        rim = Math.hypot(W, H) / 2 / (1 - SIZE * 0.3);
        dots = Math.min(devicePixelRatio || 1, 2);
        [canvas.width, canvas.height] = [W * dots, H * dots];
        paint();
      };
      lay();
      room.dataset.ready = "";
      /** The question at a point. */
      const find = (x: number, y: number) => {
        const [dx, dy] = [x - W / 2, y - H / 2];
        // The letters stand on the line, so their middle is a little further out.
        const r = Math.max(1, Math.hypot(dx, dy) / (1 + SIZE * 0.3));
        const angle = Math.atan2(dy, dx) + Math.PI / 2;
        const u = angle + TURN * Math.round((Math.log(rim / r) / IN - angle) / TURN);
        const at = round(phase + u, whole);
        let q = begins.findIndex((b) => b > at) - 1;
        if (q < 0) q = begins.length - 1;
        return q;
      };
      const open = (q: number, keys: boolean) => {
        const [id, title, kind, gist] = all[q];
        setCard({ entry: { id, title, kind, gist }, keys });
      };
      let held: { id: number; x: number; y: number; angle: number; moved: boolean } | null = null;
      const angleAt = (e: PointerEvent) => {
        const at = canvas.getBoundingClientRect();
        return Math.atan2(e.clientY - at.top - H / 2, e.clientX - at.left - W / 2);
      };
      canvas.onpointerdown = (e) => {
        // A second finger ends the pull.
        if (held || e.button !== 0) return void (held = null);
        held = { id: e.pointerId, x: e.clientX, y: e.clientY, angle: angleAt(e), moved: false };
        canvas.setPointerCapture(e.pointerId);
      };
      canvas.onpointermove = (e) => {
        if (e.pointerId !== held?.id) return;
        held.moved ||= Math.hypot(e.clientX - held.x, e.clientY - held.y) > 5;
        const angle = angleAt(e);
        if (held.moved) {
          phase -= round(angle - held.angle + Math.PI, TURN) - Math.PI;
          draw();
        }
        held.angle = angle;
      };
      canvas.onpointerup = (e) => {
        if (e.pointerId !== held?.id) return;
        if (!held.moved) {
          const at = canvas.getBoundingClientRect();
          open(find(e.clientX - at.left, e.clientY - at.top), false);
        }
        held = null;
      };
      canvas.onpointercancel = () => (held = null);
      // From the keyboard, one question after the other comes to the same place, left of the top.
      let q = -1;
      room.onkeydown = (e) => {
        if (e.altKey || e.ctrlKey || e.metaKey || e.target !== room) return;
        const by = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[e.key];
        if (by) {
          e.preventDefault();
          q = q < 0 ? find(W / 2, H * 0.2) : (q + by + all.length) % all.length;
          const r = Math.min(W, H) * (phone() ? 0.42 : 0.36);
          const place = Math.round(Math.log(rim / r) / IN / TURN) * TURN - 1;
          phase = begins[q] - place;
          draw();
          setUnder(all[q][1]);
        } else if (e.key === "Enter" && q >= 0) open(q, true);
      };
      const calm = matchMedia("(prefers-reduced-motion: reduce)");
      let was = scrollY;
      const wind = () => {
        const by = scrollY - was;
        was = scrollY;
        if (calm.matches || held) return;
        const at = room.getBoundingClientRect();
        if (at.bottom < 0 || at.top > innerHeight) return;
        phase += by / 260;
        draw();
      };
      addEventListener("scroll", wind, { passive: true });
      const unwatch = onSize(room, lay);
      leave = () => {
        unwatch();
        cancelAnimationFrame(asked);
        removeEventListener("scroll", wind);
      };
    };
    void document.fonts
      .load('500 100px "Newsreader Cut"', "AaÅéő")
      .catch(() => {})
      .then(() => here && start());
    return () => {
      here = false;
      leave();
    };
  }, [all]);

  return (
    <>
      {!!all?.length && (
        <div ref={box} className="spiral" tabIndex={0} role="application" aria-label="The questions of the catalogue on a spiral. The arrow keys go from one to the next, Enter opens it.">
          <canvas ref={sheet} />
          <p className="spiral__under" role="status">
            {under}
          </p>
        </div>
      )}
      <Card entry={card?.entry ?? null} keys={card?.keys ?? false} close={() => setCard(null)} />
    </>
  );
}
