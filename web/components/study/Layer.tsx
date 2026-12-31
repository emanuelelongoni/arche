"use client";

import { lightNow, onLight } from "../../lib/light";
import { useRouter } from "next/navigation";
import { createPortal } from "react-dom";
import { useCallback, useEffect, useMemo, useRef, useState } from "react";
import { INK, outline } from "../../lib/study/ink";
import type { Matrix, Space } from "../../lib/study/space";
import { merge } from "../../lib/study/backup";
import { blank, newId, save, usePaper, type Mark, type Pt, type Stroke, type Thing } from "../../lib/study/store";
import { pencilUsed, tools, useTools } from "../../lib/study/tool";
import { Finder } from "./Finder";
import type { Marking } from "./Marks";
import { Card, Marks, ObjectMenu } from "./parts";
import { Tools } from "./Tools";

const SIZE = 2.6;
type Held = { strokes: Stroke[]; things: Thing[] };
type Menu = { type: "link" | "object"; x: number; y: number } | null;

/**
 * Where one writes: over a page, over the crown, or on a whiteboard. A pencil writes at once, and
 * its tap is still a click. A mouse or a finger writes when the pencil case is open.
 */
export function Layer({ id, title, space, host, board }: { id: string; title: string; space: Space; host: HTMLElement; board?: boolean }) {
  const [past, setPast] = useState<Held[]>([]);
  const [future, setFuture] = useState<Held[]>([]);
  // What comes from another device is no step made here: it belongs to every state one can go back to.
  const [paper, change] = usePaper(id, title, (before, after) => {
    const with_ = (m: Held): Held => {
      const [{ strokes, things }] = merge(before, { ...before, ...m, changed: after.changed + 1 }, after);
      return { strokes, things };
    };
    setPast((x) => x.map(with_));
    setFuture((x) => x.map(with_));
  });
  const { on: opened, tool, ink } = useTools();
  const on = opened || !!board;
  const router = useRouter();
  const root = useRef<HTMLDivElement>(null);
  const groups = useRef(new Map<string, SVGGElement>());
  const cards = useRef(new Map<string, HTMLDivElement>());
  const wet = useRef<SVGPathElement>(null);
  const marking = useRef<Marking>(null);
  const [editing, setEditing] = useState<string | null>(null);
  const [menu, setMenu] = useState<Menu>(null);
  const [gone, setGone] = useState<string | null>(null);
  const latest = useRef(paper);
  latest.current = paper;

  const alter = useCallback(
    (f: (m: Held) => Partial<Held>, remember = true) => {
      const p = latest.current;
      if (!p) return;
      const before = { strokes: p.strokes, things: p.things };
      if (remember) {
        setPast((x) => [...x.slice(-80), before]);
        setFuture([]);
        setGone(null);
      }
      change((q) => ({ ...q, ...f(q) }));
    },
    [change],
  );
  const step = (from: Held[], setFrom: typeof setPast, setTo: typeof setPast) => {
    const m = from.at(-1);
    const p = latest.current;
    if (!m || !p) return;
    setFrom(from.slice(0, -1));
    setTo((x) => [...x, { strokes: p.strokes, things: p.things }]);
    change((q) => ({ ...q, ...m }));
  };

  /** Takes something away, and offers for a while to put it back. */
  const discard = useCallback(
    (thing: Thing) => {
      alter((p) => ({ things: p.things.filter((o) => o.id !== thing.id) }));
      setEditing((id) => (id === thing.id ? null : id));
      setGone(thing.type === "board" ? "Taken off this page. The whiteboard itself is still on your desk." : "Removed.");
    },
    [alter],
  );
  useEffect(() => {
    if (!gone) return;
    const wait = setTimeout(() => setGone(null), 8000);
    return () => clearTimeout(wait);
  }, [gone]);

  // Everything stands by the matrix of its anchor. This runs at every frame of a movement, so it does not go through React.
  const place = useCallback(() => {
    const known = new Map<string, Matrix | null>();
    const at = (key: string) => {
      if (!known.has(key)) known.set(key, space.matrix(key));
      return known.get(key)!;
    };
    const sheets = papers(space);
    for (const [key, g] of groups.current) {
      const m = at(key);
      g.style.display = m ? "" : "none";
      if (!m) continue;
      g.setAttribute("transform", `translate(${m.x} ${m.y}) scale(${m.k})`);
      const strokes = latest.current?.strokes.filter((s) => s.at === key) ?? [];
      strokes.forEach((s, i) => g.children[i]?.classList.toggle("light-day", onPaper(s, m, sheets)));
    }
    for (const t of latest.current?.things ?? []) {
      const el = cards.current.get(t.id);
      const m = at(t.at);
      if (!el) continue;
      el.style.display = m ? "" : "none";
      if (m) el.style.transform = `translate(${m.x + t.x * m.k}px, ${m.y + t.y * m.k}px) scale(${m.k})`;
    }
  }, [space]);
  useEffect(() => {
    const gone = new AbortController();
    const all = () => (place(), marking.current?.place());
    onLight(all, gone.signal);
    const off = space.watch(all);
    return () => (gone.abort(), off());
  }, [space, place]);
  useEffect(place);

  const put = useCallback(
    (x: number, y: number, thing: Record<string, unknown> & { type: Thing["type"] }) => {
      const a = space.anchorAt(x, y);
      const m = space.matrix(a.key) ?? { x: 0, y: 0, k: 1 };
      // A note opened for writing needs its width; on a page nothing may stand outside it.
      const [u, v] = space.toLayer(board ? x : Math.max(8, Math.min(x, innerWidth - (thing.type === "object" ? 480 : 360))), y);
      const made = { id: newId(), at: a.key, quote: a.quote, x: (u - m.x) / m.k, y: (v - m.y) / m.k, ...thing } as unknown as Thing;
      alter((p) => ({ things: [...p.things, made] }));
      return made.id;
    },
    [alter, board, space],
  );

  // ── The pencil ────────────────────────────────────────────────────────────────────────────
  useEffect(() => {
    let now: { pointer: number; stroke: Stroke; m: Matrix; x: number; y: number; t: number; far: number; pen: boolean; sheets: ReturnType<typeof papers> } | null = null;
    /** Over words the highlighter and the comment take the words. The highlighter's stroke is kept beside, to go back to. */
    let choosing: { pointer: number; comment: boolean; words: boolean; x: number; y: number; t: number; far: number; stroke?: Stroke; m: Matrix } | null = null;
    let rubbing: { pointer: number; before: Held; any: boolean; x: number; y: number; far: number } | null = null;
    let last = { t: -1e9, x: 0, y: 0 };
    let quietUntil = 0;
    let rubbedOut = -1e9;
    let stylus = false;
    const fingers = new Map<number, { x: number; y: number }>();
    let apart = 0;
    let dragging: number | null = null;

    const local = (e: PointerEvent, m: Matrix): Pt => {
      const [x, y] = space.toLayer(e.clientX, e.clientY);
      return [(x - m.x) / m.k, (y - m.y) / m.k, e.pointerType === "pen" ? Math.max(0.08, e.pressure) : 0.5];
    };
    const paint = () => {
      if (!wet.current) return;
      if (!now) return wet.current.setAttribute("d", "");
      const { stroke: s, m, sheets } = now;
      wet.current.setAttribute("d", outline(s.pts, s.size, s.tool, false));
      wet.current.setAttribute("transform", `translate(${m.x} ${m.y}) scale(${m.k})`);
      wet.current.classList.toggle("light-day", onPaper(s, m, sheets));
      wet.current.style.fill = INK[s.ink];
      wet.current.style.opacity = s.tool === "marker" ? "0.22" : "1";
    };
    const rub = (e: PointerEvent) => {
      const p = latest.current;
      if (!p || !rubbing) return;
      const mark = marking.current?.at(e.clientX, e.clientY, true);
      // A highlight goes like ink. A comment does not go because the eraser passed over the words it is on.
      if (mark && p.things.some((t) => t.id === mark.id)) {
        rubbing.any = true;
        alter((q) => ({ things: q.things.filter((t) => t.id !== mark.id) }), false);
      }
      const reach = 11;
      const hit = p.strokes.filter((s) => {
        const m = space.matrix(s.at);
        if (!m) return false;
        const [x, y] = local(e, m);
        return s.pts.some((q, i) => {
          // The distance to the piece of the stroke that ends here, not only to its points.
          const o = s.pts[Math.max(0, i - 1)];
          const [dx, dy] = [q[0] - o[0], q[1] - o[1]];
          const along = dx || dy ? Math.min(1, Math.max(0, ((x - o[0]) * dx + (y - o[1]) * dy) / (dx * dx + dy * dy))) : 0;
          return Math.hypot(o[0] + along * dx - x, o[1] + along * dy - y) * m.k < reach;
        });
      });
      if (!hit.length) return;
      rubbing.any = true;
      alter((q) => ({ strokes: q.strokes.filter((s) => !hit.includes(s)) }), false);
    };

    const down = (e: PointerEvent) => {
      const t = e.target as HTMLElement;
      const pen = e.pointerType === "pen";
      const { ink, pencil, chosen } = tools.get();
      const ours = board || tools.get().on;
      // With the case shut a pencil writes, whatever was in hand last.
      const tool = tools.get().tool === "comment" && (board || !ours) ? "pen" : tools.get().tool;
      // The eraser takes away the thing it is put down on. Passing over one while rubbing out ink does not.
      const card = t.closest?.<HTMLElement>(".card, [data-mark]");
      if (card && e.button === 0 && ((ours && tool === "eraser") || (pen && e.buttons & 32))) {
        const thing = latest.current?.things.find((o) => o.id === card.dataset.mark || cards.current.get(o.id) === card);
        if (!thing) return;
        e.preventDefault();
        e.stopPropagation();
        rubbedOut = e.timeStamp;
        return discard(thing);
      }
      // Fields take the pencil themselves: on an iPad handwriting becomes text there.
      if (t.closest?.("[data-study]:not([data-ground]), input, textarea, select")) return;
      if (e.button > 0 && !(pen && e.button === 5) && !(board && e.button === 1)) return;
      // A palm: it comes with the pencil, just after it, or is broad.
      if (e.pointerType === "touch" && pencil && (now || choosing || rubbing || e.timeStamp - last.t < 500 || e.width > 46)) return;
      if (e.pointerType === "touch" && board) {
        fingers.set(e.pointerId, { x: e.clientX, y: e.clientY });
        apart = 0;
        if (fingers.size > 1) {
          // A second finger: it was a movement and not a stroke.
          now = null;
          paint();
          return;
        }
      }
      if (pen) pencilUsed();
      const moves = board && (tool === "hand" || e.button === 1 || (e.pointerType === "touch" && pencil));
      if (moves) {
        dragging = e.pointerId;
        fingers.set(e.pointerId, { x: e.clientX, y: e.clientY });
        host.setPointerCapture?.(e.pointerId);
        e.preventDefault();
        return;
      }
      if (!pen && (!ours || tool === "hand" || (e.pointerType === "touch" && pencil))) return;
      if (ours && (tool === "text" || tool === "board" || tool === "link" || tool === "object")) {
        e.preventDefault();
        e.stopPropagation();
        quietUntil = e.timeStamp + 700;
        const { clientX: x, clientY: y } = e;
        if (tool === "text") setEditing(put(x, y, { type: "text", source: "", hand: null }));
        else if (tool === "board") {
          const id = `board:${newId()}`;
          void save({ ...blank(id, "Whiteboard"), parent: board ? latest.current?.id : undefined });
          put(x, y, { type: "board", board: id });
        } else setMenu({ type: tool, x, y });
        tools.set({ tool: board ? "hand" : "pen" });
        return;
      }
      e.preventDefault();
      e.stopPropagation();
      // The other end of some pencils rubs out.
      if ((ours && tool === "eraser") || e.buttons & 32) {
        rubbing = { pointer: e.pointerId, before: { strokes: latest.current?.strokes ?? [], things: latest.current?.things ?? [] }, any: false, x: e.clientX, y: e.clientY, far: 0 };
        rub(e);
        return;
      }
      if (chosen) tools.set({ chosen: null });
      const a = space.anchorAt(e.clientX, e.clientY);
      const m = space.matrix(a.key) ?? { x: 0, y: 0, k: 1 };
      if (!board && (tool === "comment" || tool === "marker")) {
        const words = !!marking.current?.begin(e.clientX, e.clientY);
        if (words || tool === "comment") {
          const stroke: Stroke | undefined = tool === "marker" ? { id: newId(), at: a.key, quote: a.quote, tool, ink, size: SIZE / m.k, pts: [local(e, m)] } : undefined;
          choosing = { pointer: e.pointerId, comment: tool === "comment", words, x: e.clientX, y: e.clientY, t: e.timeStamp, far: 0, stroke, m };
          return;
        }
      }
      now = {
        pointer: e.pointerId,
        m,
        x: e.clientX,
        y: e.clientY,
        t: e.timeStamp,
        far: 0,
        pen,
        // Measured once: the page does not move under a stroke.
        sheets: papers(space),
        stroke: { id: newId(), at: a.key, quote: a.quote, tool: tool === "marker" ? "marker" : "pen", ink, size: SIZE / m.k, pts: [local(e, m)] },
      };
      paint();
    };
    const move = (e: PointerEvent) => {
      const was = fingers.get(e.pointerId);
      if (was && board) {
        fingers.set(e.pointerId, { x: e.clientX, y: e.clientY });
        if (fingers.size > 1) {
          const [p, q] = [...fingers.values()];
          const d = Math.hypot(p.x - q.x, p.y - q.y);
          if (apart) space.zoom?.((p.x + q.x) / 2, (p.y + q.y) / 2, d / apart);
          apart = d;
          space.pan?.((e.clientX - was.x) / 2, (e.clientY - was.y) / 2);
          return;
        }
        if (dragging === e.pointerId) return space.pan?.(e.clientX - was.x, e.clientY - was.y);
      }
      if (rubbing?.pointer === e.pointerId) {
        e.stopPropagation();
        rubbing.far = Math.max(rubbing.far, Math.hypot(e.clientX - rubbing.x, e.clientY - rubbing.y));
        return rub(e);
      }
      if (choosing?.pointer === e.pointerId) {
        e.stopPropagation();
        choosing.far = Math.max(choosing.far, Math.hypot(e.clientX - choosing.x, e.clientY - choosing.y));
        choosing.stroke?.pts.push(local(e, choosing.m));
        // Several movements may come within a frame, and one drawing of them is enough.
        if (choosing.far >= 4) reach(e.clientX, e.clientY);
        return;
      }
      if (now?.pointer !== e.pointerId) return;
      e.stopPropagation();
      now.far = Math.max(now.far, Math.hypot(e.clientX - now.x, e.clientY - now.y));
      const all = e.getCoalescedEvents?.() ?? [];
      for (const p of all.length ? all : [e]) now.stroke.pts.push(local(p, now.m));
      paint();
    };
    let [frame, to] = [0, [0, 0]];
    const reach = (x: number, y: number) => {
      to = [x, y];
      frame ||= requestAnimationFrame(() => {
        frame = 0;
        if (choosing) marking.current?.reach(to[0], to[1]);
      });
    };
    /** The click of a tap, where the browser was kept from making one. It says where it was, since marked words are found by that. */
    const press = (x: number, y: number) => {
      if (!stylus) return;
      quietUntil = 0;
      document.elementFromPoint(x, y)?.dispatchEvent(new MouseEvent("click", { bubbles: true, cancelable: true, composed: true, view: window, clientX: x, clientY: y }));
    };
    const up = (e: PointerEvent) => {
      fingers.delete(e.pointerId);
      apart = 0;
      if (dragging === e.pointerId) dragging = null;
      if (rubbing?.pointer === e.pointerId) {
        const { before, any, x, y, far } = rubbing;
        rubbing = null;
        quietUntil = e.timeStamp + 400;
        if (any) {
          setPast((x) => [...x.slice(-80), before]);
          setFuture([]);
        } else if (far < 4 && e.type !== "pointercancel") {
          // Put down on the words of a comment and lifted again: that one is meant, and it can be put back.
          const mark = marking.current?.at(x, y);
          if (mark) discard(mark);
        }
        return;
      }
      if (choosing?.pointer === e.pointerId) {
        const { comment, far, stroke, x, y, t } = choosing;
        choosing = null;
        cancelAnimationFrame(frame);
        frame = 0;
        if (e.type === "pointercancel") return marking.current?.leave();
        // With the case shut a tap of the pencil is a click, with the highlighter in hand too.
        if (!tools.get().on && far < 4 && e.timeStamp - t < 350) {
          marking.current?.leave();
          return press(x, y);
        }
        last = { t: e.timeStamp, x: e.clientX, y: e.clientY };
        quietUntil = e.timeStamp + 400;
        if (far >= 4) marking.current?.reach(e.clientX, e.clientY);
        return marking.current?.end(far < 4, x, y, comment, stroke);
      }
      if (now?.pointer !== e.pointerId) return;
      const { stroke, far, t, pen, x, y } = now;
      now = null;
      paint();
      if (e.type === "pointercancel" && far < 4) return;
      const ours = board || tools.get().on;
      const tap = far < 4 && e.timeStamp - t < 350;
      // With the case closed a tap of the pencil is a click, unless it is the dot of an i just written.
      const dot = e.timeStamp - last.t < 1500 && Math.hypot(x - last.x, y - last.y) < 160;
      if (pen && !ours && tap && !dot) {
        return press(x, y);
      }
      last = { t: e.timeStamp, x, y };
      quietUntil = e.timeStamp + 400;
      alter((p) => ({ strokes: [...p.strokes, stroke] }));
    };
    // After a stroke, what the browser takes for a click on the text under it is not one.
    const click = (e: MouseEvent) => {
      // What stood under the thing just taken away was not pressed.
      if (e.timeStamp - rubbedOut < 500) return e.preventDefault(), e.stopPropagation();
      if (e.timeStamp < quietUntil && e.isTrusted && !(e.target as Element).closest?.("[data-study]:not([data-ground])")) {
        e.preventDefault();
        e.stopPropagation();
      }
    };
    // An iPad scrolls at the touch of a pencil unless the touch is refused.
    const touch = (e: TouchEvent) => {
      const t = e.changedTouches[0] as Touch & { touchType?: string };
      const field = (e.target as Element).closest?.("[data-study]:not([data-ground]), input, textarea, select");
      if (field) return;
      stylus = t?.touchType === "stylus";
      const { on, tool, pencil } = tools.get();
      if (stylus || (board && true) || (on && !pencil && tool !== "hand")) e.preventDefault();
    };
    const wheel = (e: WheelEvent) => {
      if (!board || (e.target as Element).closest?.(".finder, textarea")) return;
      e.preventDefault();
      if (e.ctrlKey || e.metaKey) space.zoom?.(e.clientX, e.clientY, Math.exp(-e.deltaY * 0.01));
      else space.pan?.(-e.deltaX, -e.deltaY);
    };
    const c = { capture: true };
    const hard = { capture: true, passive: false };
    host.addEventListener("pointerdown", down, c);
    addEventListener("pointermove", move, c);
    addEventListener("pointerup", up, c);
    addEventListener("pointercancel", up, c);
    host.addEventListener("click", click, c);
    host.addEventListener("touchstart", touch, hard);
    host.addEventListener("touchmove", touch, hard);
    host.addEventListener("wheel", wheel, { passive: false });
    return () => {
      host.removeEventListener("pointerdown", down, c);
      removeEventListener("pointermove", move, c);
      removeEventListener("pointerup", up, c);
      removeEventListener("pointercancel", up, c);
      host.removeEventListener("click", click, c);
      host.removeEventListener("touchstart", touch, hard);
      host.removeEventListener("touchmove", touch, hard);
      host.removeEventListener("wheel", wheel);
    };
  }, [alter, board, discard, host, put, space]);

  // While the case is open the page shows it, by the cursor and by not being selected. On a whiteboard and the crown
  // the style sheet does that. A page has twenty thousand elements, all of which would be styled anew each time the case
  // is opened or another tool taken, a quarter of a second on a slow machine. So there only what is under the cursor is.
  const page = host === document.body;
  useEffect(() => {
    if (!page && on) host.dataset.writing = tool;
    return () => void delete host.dataset.writing;
  }, [host, on, page, tool]);
  useEffect(() => {
    if (!page || !on) return;
    const own = "[data-study]:not([data-ground]), input, textarea, select, [contenteditable]";
    let put = () => {};
    const over = (e: PointerEvent) => {
      put();
      put = () => {};
      const el = e.target;
      if (!(el instanceof HTMLElement || el instanceof SVGElement) || el.closest(own) || el.getElementsByTagName("*").length > 400) return;
      const was = el.style.cursor;
      el.style.cursor = "crosshair";
      put = () => void (el.style.cursor = was);
    };
    const select = (e: Event) => {
      const el = e.target instanceof Element ? e.target : (e.target as Node).parentElement;
      if (!el?.closest(own)) e.preventDefault();
    };
    host.addEventListener("pointerover", over);
    host.addEventListener("selectstart", select);
    return () => {
      put();
      host.removeEventListener("pointerover", over);
      host.removeEventListener("selectstart", select);
    };
  }, [host, on, page]);

  const undo = () => (setGone(null), step(past, setPast, setFuture));
  const redo = () => step(future, setFuture, setPast);
  useEffect(() => {
    if (!on) return;
    const keys = (e: KeyboardEvent) => {
      if ((e.target as Element).closest?.("input, textarea, select, [contenteditable]")) return;
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "z") {
        e.preventDefault();
        if (e.shiftKey) redo();
        else undo();
      } else if (e.key === "Escape") {
        setMenu(null);
        if (!board) tools.set({ on: false });
      }
    };
    addEventListener("keydown", keys);
    return () => removeEventListener("keydown", keys);
  });

  const sorted = useMemo(() => {
    const by = new Map<string, Stroke[]>();
    for (const s of paper?.strokes ?? []) by.set(s.at, [...(by.get(s.at) ?? []), s]);
    return [...by];
  }, [paper?.strokes]);

  const marks = useMemo(() => (paper?.things ?? []).filter((t): t is Mark => t.type === "mark"), [paper?.things]);
  // Once they are here this is drawn again, and so everything is put in its place.
  const cardsHere = Card.useHere(on || (paper?.things.length ?? 0) > marks.length).here;
  const marksHere = Marks.useHere((on && !board) || marks.length > 0).here;
  const layer = useCallback(() => root.current, []);
  const hold = useCallback((id: string, el: HTMLDivElement | null) => void (el ? cards.current.set(id, el) : cards.current.delete(id)), []);

  if (!paper) return <div className="layer" ref={root} />;
  const spot = menu && { left: Math.min(menu.x, innerWidth - 340), top: Math.min(menu.y, innerHeight - 330) };
  const written = (
      <div className="layer" ref={root} data-ground="" data-study="" data-writing={page && on ? tool : undefined}>
        <svg className="layer__ink" aria-hidden="true">
          {sorted.map(([key, strokes]) => (
            <g key={key} ref={(el) => void (el ? groups.current.set(key, el) : groups.current.delete(key))}>
              {strokes.map((s) => (
                <Line key={s.id} s={s} />
              ))}
            </g>
          ))}
          <path ref={wet} />
        </svg>
        {marksHere && <Marks.Show ref={marking} marks={marks} space={space} host={host} layer={layer} ink={ink} alter={alter} discard={discard} hold={hold} />}
        {cardsHere && paper.things.map((t) => t.type !== "mark" && (
          <Card.Show
            key={t.id}
            thing={t}
            editing={editing === t.id}
            onEdit={(yes) => {
              setEditing(yes ? t.id : null);
              // A note left empty was not meant.
              if (!yes && t.type === "text" && !t.source.trim() && !t.hand?.strokes.length) alter((p) => ({ things: p.things.filter((o) => o.id !== t.id) }), false);
            }}
            hold={(el) => void (el ? cards.current.set(t.id, el) : cards.current.delete(t.id))}
            scale={() => space.matrix(t.at)?.k ?? 1}
            onChange={(more, remember) => alter((p) => ({ things: p.things.map((o) => (o.id === t.id ? ({ ...o, ...more } as Thing) : o)) }), remember)}
            onRemove={() => discard(t)}
            open={(href) => router.push(href)}
          />
        ))}
      </div>
  );
  return (
    <>
      {/* Over the crown the writing lies in its stage; over a page, in the body, where it is already. */}
      {host === document.body || board ? written : createPortal(written, host)}
      {menu?.type === "link" && (
        <div className="popup" style={spot!}>
          <Finder onClose={() => setMenu(null)} onPick={(p) => (put(menu.x, menu.y, { type: "link", ...p }), setMenu(null))} />
        </div>
      )}
      {menu?.type === "object" && (
        <div className="popup" style={spot!} data-study="">
          <ObjectMenu.Show onPick={(name, state) => (put(menu.x, menu.y, { type: "object", name, state }), setMenu(null))} />
        </div>
      )}
      {gone && (
        <p className="gone" role="status" data-study="">
          {gone}
          <button type="button" onClick={undo}>
            Put it back
          </button>
        </p>
      )}
      <Tools
        clear={() => {
          alter(() => ({ strokes: [], things: [] }));
          setEditing(null);
          setGone(board ? "This whiteboard is empty." : "Everything you put on this page is gone.");
        }}
        board={board} undo={past.length ? undo : undefined} redo={future.length ? redo : undefined} written={paper.strokes.length + paper.things.length > 0} ink={ink} />
    </>
  );
}

/** At night some sheets on the page stay light: pictures, exercises, work with a paper of its own. Ink on them has to be
 * the dark ink of the day. Where they are, in pixels of the layer; none at another hour, when every page is light. */
function papers(space: Space) {
  if (lightNow() !== "night") return [];
  return [...document.querySelectorAll("[data-said~='shade'], .light-day:not(path, .light-turns, .light-dark, .inq__piece:not([data-said~='shade']))")].map((e) => {
    const r = e.getBoundingClientRect();
    const [x, y] = space.toLayer(r.left, r.top);
    return { x, y, w: r.width, h: r.height };
  });
}
/** Whether the middle of a stroke lies on one of them. */
function onPaper(s: Stroke, m: Matrix, sheets: ReturnType<typeof papers>) {
  if (!sheets.length) return false;
  const p = s.pts[s.pts.length >> 1];
  const [x, y] = [m.x + p[0] * m.k, m.y + p[1] * m.k];
  return sheets.some((r) => x >= r.x && x <= r.x + r.w && y >= r.y && y <= r.y + r.h);
}

function Line({ s }: { s: Stroke }) {
  const d = useMemo(() => outline(s.pts, s.size, s.tool), [s]);
  return <path d={d} style={{ fill: INK[s.ink], opacity: s.tool === "marker" ? 0.22 : 1 }} />;
}
