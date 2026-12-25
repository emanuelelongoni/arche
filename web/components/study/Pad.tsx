"use client";

import { memo, useEffect, useLayoutEffect, useMemo, useRef, useState, type PointerEvent as Press } from "react";
import { back, checkedText, doStep, nameOf, room, touching, type Step } from "../../lib/handwriting/lines";
import { boundsOf, outline } from "../../lib/study/ink";
import type { Hand, Pt } from "../../lib/study/store";
import { pencilUsed, tools } from "../../lib/study/tool";
import type { Size } from "./MathField";

const PEN = 3.4;
const RULE = 44;
const TALL: Record<Size, number> = { line: 132, short: 220, proof: 440 };
const Line = memo(function Line({ pts }: { pts: Pt[] }) {
  return <path d={useMemo(() => outline(pts, PEN), [pts])} />;
});

type Tool = "pen" | "eraser" | "room";
const NAME: Record<Tool, string> = { pen: "Pencil", eraser: "Eraser", room: "Make room" };

/** Ruled paper to write on by hand. It grows as it fills. Once a pencil has been used, a finger only scrolls. */
export function Pad({ hand, onChange, size = "short" }: { hand: Hand | null; onChange: (h: Hand | null) => void; size?: Size }) {
  const [wide, setWide] = useState(640);
  const h: Hand = hand ?? { strokes: [], width: wide, height: TALL[size] };
  const tall = Math.max(h.height, TALL[size]);
  const svg = useRef<SVGSVGElement>(null);
  const wet = useRef<SVGPathElement>(null);
  const [tool, setTool] = useState<Tool>("pen");
  const [past, setPast] = useState<Step[]>([]);
  const [future, setFuture] = useState<Step[]>([]);
  // Several changes may come before the next drawing.
  const now = useRef({ h, onChange, tool });
  now.current = { h, onChange, tool };
  const live = useRef<{ pointer: number; pts: Pt[] } | null>(null);
  const rub = useRef<{ pointer: number; cut: Pt[][] } | null>(null);
  const lastPen = useRef(-1e9);
  const pen = useRef(false);

  // New paper is as wide as the place it has, so that a pencil writes at its own size.
  useLayoutEffect(() => setWide(Math.round(Math.min(900, Math.max(340, svg.current!.clientWidth || 640)))), []);

  const put = (next: Hand) => {
    now.current.h = next;
    // Cleared paper keeps what was read, in case the ink is put back.
    now.current.onChange(next.strokes.length || next.read ? next : null);
  };
  const act = (s: Step) => {
    if (!s.add.length && !s.cut.length) return;
    const next = doStep(now.current.h, s);
    const low = Math.max(0, ...s.add.flat().map((p) => p[1]));
    put({ ...next, height: Math.max(tall, low + 60 > tall ? Math.ceil((low + 120) / RULE) * RULE : 0) });
    setPast((x) => [...x.slice(-200), s]);
    setFuture([]);
  };
  const undo = (s: Step | undefined, from: typeof setPast, to: typeof setPast) => {
    if (!s) return;
    put(doStep(now.current.h, back(s)));
    from((x) => x.slice(0, -1));
    to((x) => [...x, back(s)]);
  };

  const at = (e: { clientX: number; clientY: number; pressure: number; pointerType: string }): Pt => {
    const b = svg.current!.getBoundingClientRect();
    const k = now.current.h.width / b.width;
    const round = (v: number, n: number) => Math.round(v * n) / n;
    return [round((e.clientX - b.left) * k, 10), round((e.clientY - b.top) * k, 10), e.pointerType === "pen" ? round(Math.max(0.08, e.pressure), 100) : 0.5];
  };
  const paint = (more: Pt[] = []) => wet.current?.setAttribute("d", live.current ? outline([...live.current.pts, ...more], PEN, "pen", false) : "");
  const rubAt = (e: Press) => {
    const [x, y] = at(e);
    const { h } = now.current;
    const reach = (12 * h.width) / svg.current!.getBoundingClientRect().width;
    const cut = touching(h.strokes, x, y, reach);
    if (!cut.length) return;
    rub.current!.cut.push(...cut);
    put(doStep(h, { add: [], cut }));
  };

  const down = (e: Press) => {
    pen.current = e.pointerType === "pen";
    if (pen.current) pencilUsed();
    // A finger or a palm, where a pencil writes.
    if (live.current || rub.current || (e.pointerType === "touch" && tools.get().pencil)) return;
    const other = pen.current && (e.buttons & 32) > 0;
    if (e.button && !other) return;
    if (tool === "room") {
      act(room(now.current.h, at(e)[1], RULE * 2));
      return setTool("pen");
    }
    svg.current!.setPointerCapture(e.pointerId);
    if (tool === "eraser" || other) {
      rub.current = { pointer: e.pointerId, cut: [] };
      return rubAt(e);
    }
    live.current = { pointer: e.pointerId, pts: [at(e)] };
    paint();
  };
  const move = (e: Press) => {
    if (rub.current?.pointer === e.pointerId) return rubAt(e);
    if (live.current?.pointer !== e.pointerId) return;
    const all = e.nativeEvent.getCoalescedEvents?.() ?? [];
    live.current.pts.push(...(all.length ? all : [e.nativeEvent]).map(at));
    // Where the pencil will be in a moment is drawn and not kept, so that the ink stays at its tip.
    paint((e.nativeEvent.getPredictedEvents?.() ?? []).map(at));
  };
  const up = (e: Press) => {
    if (e.pointerType === "pen") lastPen.current = e.timeStamp;
    if (rub.current?.pointer === e.pointerId) {
      const { cut } = rub.current;
      rub.current = null;
      if (cut.length) (setPast((x) => [...x.slice(-200), { add: [], cut }]), setFuture([]));
    }
    if (live.current?.pointer !== e.pointerId) return;
    const { pts } = live.current;
    live.current = null;
    paint();
    // A movement the browser took over, before anything was written.
    if (e.type !== "pointercancel" || pts.length > 3) act({ add: [pts], cut: [] });
  };

  // An iPad scrolls at the touch of a pencil unless the touch is refused. A finger may scroll once there is a pencil.
  useEffect(() => {
    const el = svg.current!;
    const touch = (e: TouchEvent) => {
      const stylus = (e.changedTouches[0] as Touch & { touchType?: string })?.touchType === "stylus";
      if (stylus || pen.current || live.current || rub.current || !tools.get().pencil || e.timeStamp - lastPen.current < 500) if (e.cancelable) e.preventDefault();
    };
    // The next touch may be a finger again.
    const lifted = (e: TouchEvent) => e.touches.length || (pen.current = false);
    const hard = { passive: false };
    el.addEventListener("touchstart", touch, hard);
    el.addEventListener("touchmove", touch, hard);
    el.addEventListener("touchend", lifted);
    return () => (el.removeEventListener("touchstart", touch), el.removeEventListener("touchmove", touch), el.removeEventListener("touchend", lifted));
  }, []);

  const some = h.strokes.length > 0;
  return (
    <div className="pad" data-study="">
      <svg ref={svg} data-tool={tool} viewBox={`0 0 ${h.width} ${tall}`} role="img" aria-label={checkedText(hand) ? `Your handwriting: ${checkedText(hand)}` : "Space to write by hand"} onPointerDown={down} onPointerMove={move} onPointerUp={up} onPointerCancel={up}>
        {Array.from({ length: Math.floor(tall / RULE) }, (_, i) => (
          <path key={i} className="pad__rule" d={`M12 ${(i + 1) * RULE}H${h.width - 12}`} />
        ))}
        {h.strokes.map((s) => (
          <Line key={nameOf(s)} pts={s} />
        ))}
        <path ref={wet} />
      </svg>
      {(some || past.length > 0) && (
        <p className="pad__acts">
          {(["pen", "eraser", "room"] as const).map((t) => (
            <button key={t} type="button" aria-pressed={tool === t} onClick={() => setTool(t)}>
              {NAME[t]}
            </button>
          ))}
          <i aria-hidden="true" />
          <button type="button" disabled={!past.length} onClick={() => undo(past.at(-1), setPast, setFuture)}>
            Undo
          </button>
          <button type="button" disabled={!future.length} onClick={() => undo(future.at(-1), setFuture, setPast)}>
            Redo
          </button>
          <button type="button" disabled={!some} onClick={() => act({ add: [], cut: h.strokes })}>
            Clear
          </button>
          {tool === "room" && <span role="status">Tap the paper. What is written below that place moves down.</span>}
        </p>
      )}
    </div>
  );
}

/** What was written by hand, to look at: all of it, or some strokes. */
export function HandView({ hand, only, label }: { hand: Hand; only?: Pt[][]; label?: string }) {
  const strokes = only ?? hand.strokes;
  const b = boundsOf(strokes.map((pts) => ({ pts })));
  if (!b) return null;
  // A single line keeps its own size; the whole keeps its place on the paper.
  const box = only ? [b.x - 6, b.y - 6, b.w + 12, b.h + 12] : [0, 0, hand.width, Math.max(b.y + b.h, 40) + 14];
  return (
    <svg className="handview" viewBox={box.join(" ")} style={only && { width: box[2] * 0.8 }} role="img" aria-label={label ?? (checkedText(hand) || "Handwriting")}>
      {strokes.map((s) => (
        <Line key={nameOf(s)} pts={s} />
      ))}
    </svg>
  );
}
