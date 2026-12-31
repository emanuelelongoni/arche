"use client";

import { useCallback, useEffect, useImperativeHandle, useLayoutEffect, useMemo, useRef, useState, type ReactNode, type Ref } from "react";
import { anchorOf, find, isHidden, type Anchor } from "../../lib/anchor";
import { isWritten } from "../../lib/study/backup";
import { lightNow } from "../../lib/light";
import { INK } from "../../lib/study/ink";
import { barsOf, between, pathOf, wordAt, type Bar } from "../../lib/study/lines";
import type { Space } from "../../lib/study/space";
import { newId, type Ink, type Mark, type Stroke, type Thing } from "../../lib/study/store";
import { tools, useTools } from "../../lib/study/tool";
import { Remark } from "./parts";

/** What the pencil asks of the marks (Layer.tsx). */
export interface Marking {
  /** Puts the pencil down. False if there are no words under it. */
  begin(x: number, y: number): boolean;
  /** Shows what would be marked. */
  reach(x: number, y: number): void;
  /** Lifts it: the words are marked, or nothing is if it was only a tap. The stroke is what was drawn meanwhile. */
  end(tap: boolean, x: number, y: number, comment: boolean, stroke?: Stroke): void;
  leave(): void;
  /** A comment that belongs to no words. */
  put(x: number, y: number): void;
  /** The mark on the words at a point, the latest of several, or of those without a comment. */
  at(x: number, y: number, bare?: boolean): Mark | null;
  /** The page has another shape now. */
  place(): void;
}
type Alter = (f: (m: { strokes: Stroke[]; things: Thing[] }) => { strokes?: Stroke[]; things?: Thing[] }, remember?: boolean) => void;
/** Where the words of a mark stand on the layer, and where its sign does. */
interface Spot {
  bars: Bar[];
  /** At night the words may stand on a sheet that stays light, and need the ink of the day. */
  light: boolean;
  x: number;
  y: number;
}
interface Open {
  id: string;
  writing: boolean;
  /** Made with the comment tool a moment ago: left empty, it was not meant. */
  fresh?: boolean;
}

const SIGN = 28;
const ICON = {
  comment: <path d="M5 5h14a1.5 1.5 0 0 1 1.5 1.5v8A1.5 1.5 0 0 1 19 16h-7l-4.5 4V16H5a1.5 1.5 0 0 1-1.5-1.5v-8A1.5 1.5 0 0 1 5 5z" />,
  loose: <path d="M9 7l1.8-1.8a4 4 0 0 1 5.6 5.6L15 12.2M15 17l-1.8 1.8a4 4 0 0 1-5.6-5.6L9 11.8M4 4l16 16" />,
  remove: <path d="M6 6l12 12M18 6L6 18" />,
};
export const Sign = ({ name }: { name: keyof typeof ICON }) => (
  <svg viewBox="0 0 24 24" width="17" height="17" aria-hidden="true">
    {ICON[name]}
  </svg>
);
const LOOSEN = "Let go of the words, and keep it as it was drawn";
const short = (s: string) => (s.length > 60 ? `${s.slice(0, 60).trimEnd()}…` : s);
const same = (a: Anchor, b: Anchor) => a.quote === b.quote && a.before === b.before && a.after === b.after && a.way === b.way;

/** The reader's own highlights and comments on a page. Only they see them. */
export function Marks({ marks: stored, space, host, layer, ink, alter, discard, hold, ref }: {
  marks: Mark[];
  space: Space;
  host: HTMLElement;
  layer: () => HTMLElement | null;
  ink: Ink;
  alter: Alter;
  discard: (t: Thing) => void;
  /** What belongs to no words is placed by the layer, like everything else on it. */
  hold: (id: string, el: HTMLDivElement | null) => void;
  ref: Ref<Marking>;
}) {
  const { on, tool, chosen } = useTools();
  const [spots, setSpots] = useState<Map<string, Spot>>(new Map());
  const [open, setOpen] = useState<Open | null>(null);
  /** A comment just begun. It is kept once something is in it, so one left empty leaves nothing behind, not even a step to undo. */
  const [draft, setDraft] = useState<Mark | null>(null);
  const marks = useMemo(() => (draft && !stored.some((m) => m.id === draft.id) ? [...stored, draft] : stored), [stored, draft]);
  // From then on it is a mark like the others, and gone when it is taken away.
  useEffect(() => {
    if (draft && stored.some((m) => m.id === draft.id)) setDraft(null);
  }, [stored, draft]);
  /** The highlight just made: for a moment it offers to let go of the words again. */
  const [made, setMade] = useState<string | null>(null);
  const wet = useRef<SVGPathElement>(null);
  const live = useRef<{ from: Range; to: Range } | null>(null);
  const now = useRef({ marks, stored, draft, ink, open, spots });
  now.current = { marks, stored, draft, ink, open, spots };
  const found = useRef(new Map<string, { range: Range | null; says: string; turn: number }>());
  /** What the hand drew, as long as the page is open: to let go of the words gives it back. */
  const drawn = useRef(new Map<string, Stroke>());
  /** Writing on a mark that stood there already is a step of its own, so that to undo an older one does not take the words with it. */
  const writing = useRef<string | null>(null);
  if (!open?.writing) writing.current = null;

  const onLayer = useCallback(
    (bars: Bar[]) => {
      const [x, y] = space.toLayer(0, 0);
      return bars.map((b) => ({ ...b, x: b.x + x, y: b.y + y }));
    },
    [space],
  );
  /** A comment on no words, until it is kept and the layer places it with everything else. */
  const stand = useCallback(
    (m: Mark, el: HTMLElement | null) => {
      const at = el && !m.anchor && m === now.current.draft && space.matrix(m.at);
      if (at) el.style.transform = `translate(${at.x + m.x * at.k}px, ${at.y + m.y * at.k}px) scale(${at.k})`;
    },
    [space],
  );
  /** Finds the words again where the page has changed, and measures where they stand. */
  const place = useCallback(() => {
    const { draft: begun } = now.current;
    if (begun && !begun.anchor) stand(begun, layer()?.querySelector<HTMLElement>(`[data-mark="${begun.id}"]`) ?? null);
    const some = now.current.marks.filter((m) => m.anchor);
    const turn = space.turn?.() ?? 0;
    const known = new Map();
    const night = lightNow() === "night";
    const next = new Map<string, Spot>();
    const taken: { x: number; y: number }[] = [];
    const main = host.querySelector("main") ?? host;
    for (const m of some) {
      let f = found.current.get(m.id);
      // On a page of another width a note in the margin may be shown at its other place.
      if (!f || (f.range && isHidden(f.range.startContainer)) || (f.turn !== turn && (!f.range || f.range.toString() !== f.says))) {
        const at = find(m.anchor!, main, known);
        const range = at instanceof Range ? at : null;
        f = { range, says: range?.toString() ?? "", turn };
        found.current.set(m.id, f);
      }
      f.turn = turn;
      if (!f.range) continue;
      const start = f.range.startContainer;
      const holder = start instanceof Element ? start : start.parentElement!;
      // In a shut fold nothing is measured: that would have the whole fold laid out. When it opens this runs again.
      const bars = holder.checkVisibility?.() === false ? [] : onLayer(barsOf(f.range));
      if (!bars.length) continue;
      // The sign stands beside the passage, below those that are there already.
      const block = holder.closest("p, li, dd, dt, h1, h2, h3, h4, table, blockquote, summary, .katex-display") ?? main;
      const [right] = space.toLayer(Math.min(block.getBoundingClientRect().right + 6, document.documentElement.clientWidth - SIGN - 4), 0);
      let y = bars[0].y + bars[0].h / 2 - SIGN / 2;
      if (isWritten(m)) {
        while (taken.some((o) => Math.abs(o.y - y) < SIGN && Math.abs(o.x - right) < SIGN)) y += 6;
        taken.push({ x: right, y });
      }
      next.set(m.id, { bars, light: night && !!holder.closest(".plate, .fig, .light-day"), x: right, y });
    }
    setSpots((was) => (JSON.stringify([...was]) === JSON.stringify([...next]) ? was : next));
  }, [host, layer, onLayer, space, stand]);
  // The first time the page may still have to be laid out, and that is not to be asked for in the middle of other work.
  const laid = useRef(false);
  useLayoutEffect(() => {
    if (laid.current) return place();
    let wait = 0;
    const frame = requestAnimationFrame(() => {
      wait = window.setTimeout(() => {
        laid.current = true;
        place();
      });
    });
    return () => (cancelAnimationFrame(frame), clearTimeout(wait));
  }, [marks, place]);

  const at = useCallback(
    (x: number, y: number, bare = false): Mark | null => {
      const [u, v] = space.toLayer(x, y);
      const hit = (m: Mark) => !(bare && isWritten(m)) && now.current.spots.get(m.id)?.bars.some((b) => u >= b.x - 3 && u <= b.x + b.w + 3 && v >= b.y - 2 && v <= b.y + b.h + 2);
      return now.current.marks.findLast(hit) ?? null;
    },
    [space],
  );
  const close = useCallback(() => {
    const o = now.current.open;
    if (!o) return;
    now.current.open = null;
    setOpen(null);
    setDraft(null);
    const m = now.current.marks.find((x) => x.id === o.id);
    if (m && !isWritten(m) && (o.fresh || !m.anchor) && now.current.stored.includes(m)) alter((p) => ({ things: p.things.filter((x) => x.id !== m.id) }), false);
  }, [alter]);
  const add = useCallback(
    (m: Omit<Mark, "id" | "type" | "source" | "hand" | "ink">, comment: boolean) => {
      const thing: Mark = { ...m, id: newId(), type: "mark", ink: now.current.ink, source: "", hand: null };
      if (comment) {
        setDraft(thing);
        setOpen({ id: thing.id, writing: true, fresh: true });
      } else alter((p) => ({ things: [...p.things, thing] }));
      return thing.id;
    },
    [alter],
  );
  const mark = useCallback(
    (range: Range, comment: boolean, stroke?: Stroke) => {
      const anchor = anchorOf(range);
      if (!anchor) return;
      getSelection()?.removeAllRanges();
      const there = now.current.marks.find((m) => m.anchor && same(m.anchor, anchor));
      if (there) {
        if (comment) setOpen({ id: there.id, writing: true });
        // The same words again, with another ink.
        else if (there.ink !== now.current.ink) alter((p) => ({ things: p.things.map((x) => (x.id === there.id ? ({ ...x, ink: now.current.ink } as Thing) : x)) }));
        return;
      }
      const b = barsOf(range)[0];
      const id = add({ at: space.anchorAt(b?.x ?? 0, b?.y ?? 0).key, x: 0, y: 0, anchor }, comment);
      if (stroke) drawn.current.set(id, stroke);
      if (!comment) setMade(id);
    },
    [add, alter, space],
  );

  /** What was tied to words becomes ink where it stands, and its comment a comment beside it. */
  const loosen = useCallback(
    (m: Mark) => {
      const spot = now.current.spots.get(m.id);
      if (!spot) return;
      const [x0, y0] = space.toLayer(0, 0);
      const placed = (x: number, y: number) => {
        const a = space.anchorAt(x - x0, y - y0);
        return { a, m: space.matrix(a.key) ?? { x: 0, y: 0, k: 1 } };
      };
      const hand = drawn.current.get(m.id);
      const strokes: Stroke[] = hand
        ? [hand]
        : spot.bars.map((b) => {
            const mid = b.y + b.h / 2;
            const { a, m: at } = placed(b.x + b.w / 2, mid);
            const [from, to] = [b.x + b.h / 2, Math.max(b.x + b.h / 2 + 1, b.x + b.w - b.h / 2)];
            const pts = Array.from({ length: 9 }, (_, i) => [(from + ((to - from) * i) / 8 - at.x) / at.k, (mid - at.y) / at.k, 0.5] as [number, number, number]);
            return { id: newId(), at: a.key, quote: a.quote, tool: "marker", ink: m.ink, size: b.h / 6 / at.k, pts };
          });
      const rest: Mark[] = [];
      if (isWritten(m)) {
        const { a, m: at } = placed(spot.x, spot.y);
        const { anchor: _, ...loose } = m;
        rest.push({ ...loose, id: newId(), at: a.key, quote: a.quote, x: (spot.x - at.x) / at.k, y: (spot.y - at.y) / at.k });
      }
      now.current.open = null;
      setOpen(null);
      setMade(null);
      alter((p) => ({ strokes: [...p.strokes, ...strokes], things: [...p.things.filter((x) => x.id !== m.id), ...rest] }));
    },
    [alter, space],
  );

  const show = (range: Range | null) => {
    if (!wet.current) return;
    wet.current.setAttribute("d", range ? pathOf(onLayer(barsOf(range))) : "");
    wet.current.style.fill = INK[now.current.ink];
  };
  useImperativeHandle(ref, () => ({
    begin(x, y) {
      close();
      setMade(null);
      const word = host === document.body ? wordAt(x, y, 5) : null;
      live.current = word && { from: word, to: word };
      return !!word;
    },
    reach(x, y) {
      if (!live.current) return;
      live.current.to = wordAt(x, y) ?? live.current.to;
      show(between(live.current.from, live.current.to));
    },
    end(tap, x, y, comment, stroke) {
      const l = live.current;
      live.current = null;
      show(null);
      if (!tap && l) return mark(between(l.from, l.to), comment, stroke);
      const there = at(x, y);
      if (there) setOpen({ id: there.id, writing: comment });
      else if (comment) this.put(x, y);
    },
    leave() {
      live.current = null;
      show(null);
    },
    put(x, y) {
      const a = space.anchorAt(x, y);
      const m = space.matrix(a.key) ?? { x: 0, y: 0, k: 1 };
      const [u, v] = space.toLayer(Math.max(4, Math.min(x - SIGN / 2, innerWidth - SIGN - 4)), y - SIGN / 2);
      add({ at: a.key, quote: a.quote, x: (u - m.x) / m.k, y: (v - m.y) / m.k }, true);
    },
    at,
    place,
  }));

  // Words selected before the case was opened, with the mouse or by keyboard, are what the tool is for.
  useEffect(() => {
    if (!on || !chosen || (tool !== "marker" && tool !== "comment")) return;
    tools.set({ chosen: null });
    const inside = chosen.commonAncestorContainer;
    if (host === document.body && document.querySelector("main")?.contains(inside)) mark(chosen, tool === "comment");
  }, [on, chosen, tool, host, mark]);

  // With the case shut, a press on marked words opens the mark, unless something else is there to be pressed.
  useEffect(() => {
    const press = (e: MouseEvent) => {
      // The words may lie under a sheet, such as the search.
      if (!now.current.spots.size || !getSelection()?.isCollapsed || !(e.target as Element).closest?.("main") || (e.target as Element).closest?.("a, button, label, input, textarea, select, summary, [role=button], [data-study]:not([data-ground])")) return;
      const m = at(e.clientX, e.clientY);
      if (m) setOpen({ id: m.id, writing: false });
    };
    host.addEventListener("click", press);
    return () => host.removeEventListener("click", press);
  }, [at, host]);

  // A formula too wide for its place is moved in it, and the words marked in it move along.
  useEffect(() => {
    let frame = 0;
    const moved = (e: Event) => {
      if (e.target === document || !now.current.spots.size || !(e.target as Element).querySelector?.(".katex")) return;
      frame ||= requestAnimationFrame(() => ((frame = 0), place()));
    };
    host.addEventListener("scroll", moved, true);
    return () => (cancelAnimationFrame(frame), host.removeEventListener("scroll", moved, true));
  }, [host, place]);

  useEffect(() => {
    if (!made) return;
    const wait = setTimeout(() => setMade(null), 6000);
    return () => clearTimeout(wait);
  }, [made]);

  // A press elsewhere, or Escape, closes what is open and does nothing else.
  useEffect(() => {
    if (!open) return;
    const away = (e: PointerEvent) => {
      const el = (e.target as Element).closest?.("[data-mark]");
      if (el?.getAttribute("data-mark") === open.id) return;
      close();
      if (!(e.target as Element).closest?.("a, button, [data-study]:not([data-ground])")) e.preventDefault(), e.stopImmediatePropagation();
    };
    const key = (e: KeyboardEvent) => {
      if (e.key !== "Escape") return;
      e.preventDefault();
      e.stopPropagation();
      const sign = layer()?.querySelector<HTMLElement>(`[data-mark="${open.id}"] .remark__sign`);
      close();
      sign?.focus({ preventScroll: true });
    };
    const wait = setTimeout(() => addEventListener("pointerdown", away, true), 0);
    addEventListener("keydown", key, true);
    return () => {
      clearTimeout(wait);
      removeEventListener("pointerdown", away, true);
      removeEventListener("keydown", key, true);
    };
  }, [open, close, layer]);

  const act = (name: keyof typeof ICON, label: string, f: () => void): ReactNode => (
    <button type="button" className={`remark__act remark__act--${name}`} aria-label={label} title={label} onClick={f}>
      <Sign name={name} />
    </button>
  );
  return (
    <>
      <svg className="layer__marks" aria-hidden="true">
        {marks.map((m) => {
          const s = spots.get(m.id);
          return s && <path key={m.id} className={`layer__mark ${s.light ? "light-day" : ""}`} data-open={open?.id === m.id || undefined} d={pathOf(s.bars)} style={{ fill: INK[m.ink] }} />;
        })}
        <path ref={wet} className="layer__mark" />
      </svg>
      {marks.map((m) => {
        const s = spots.get(m.id);
        if (m.anchor && !s) return null;
        const mine = open?.id === m.id ? open : null;
        const some = isWritten(m);
        const last = s?.bars.at(-1);
        // What opens stands below the words, and the sign beside the passage.
        const below = s && last ? { x: last.x + last.w - s.x - 40, y: last.y + last.h + 8 - s.y } : { x: 0, y: SIGN + 6 };
        return (
          <div key={m.id} ref={m.anchor ? undefined : (el) => (hold(m.id, el), stand(m, el))} className="remark" data-study="" data-mark={m.id} style={s && { transform: `translate(${s.x}px, ${s.y}px)` }}>
            <button
              type="button"
              className="remark__sign"
              data-bare={!some && !!m.anchor ? "" : undefined}
              aria-expanded={!!mine}
              aria-label={!m.anchor ? "Your comment" : `${some ? "Your comment on" : "Your highlight"}: ${short(m.anchor.quote)}`}
              style={{ color: INK[m.ink] }}
              onClick={() => (mine ? close() : setOpen({ id: m.id, writing: false }))}
            >
              <Sign name="comment" />
            </button>
            {mine && (some || mine.writing) && (
              <Beside at={below} wide>
                <Remark.Show
                  mark={m}
                  writing={mine.writing}
                  onWrite={() => setOpen({ ...mine, writing: true })}
                  onChange={({ source, hand }) => {
                    if (writing.current !== m.id && m === draft && !isWritten({ source, hand })) return;
                    const first = writing.current !== m.id;
                    writing.current = m.id;
                    const next = { ...m, source, hand };
                    alter((p) => ({ things: p.things.some((x) => x.id === m.id) ? p.things.map((x) => (x.id === m.id ? ({ ...x, source, hand } as Thing) : x)) : [...p.things, next] }), first);
                  }}
                  onDone={close}
                />
                <p className="remark__foot">
                  <span>Private: no reader or editor sees this.</span>
                  {m.anchor && m !== draft && act("loose", LOOSEN, () => loosen(m))}
                  {act("remove", "Remove", () => (m === draft ? close() : (setOpen(null), setDraft(null), discard(m))))}
                </p>
              </Beside>
            )}
            {mine && !some && !mine.writing && (
              <Beside at={below}>
                {act("comment", "Add a comment. It is private", () => setOpen({ id: m.id, writing: true }))}
                {m.anchor && act("loose", LOOSEN, () => loosen(m))}
                {act("remove", "Remove", () => (setOpen(null), discard(m)))}
              </Beside>
            )}
            {!mine && made === m.id && (
              <Beside at={{ ...below, x: below.x + 34 }} quiet>
                {act("loose", LOOSEN, () => loosen(m))}
              </Beside>
            )}
          </div>
        );
      })}
    </>
  );
}

/** What stands by a mark, moved so far that it is within the window. */
function Beside({ at, wide, quiet, children }: { at: { x: number; y: number }; wide?: boolean; quiet?: boolean; children: ReactNode }) {
  const box = useRef<HTMLDivElement>(null);
  const [x, setX] = useState(at.x);
  useLayoutEffect(() => {
    const el = box.current!;
    const from = el.parentElement!.getBoundingClientRect().left;
    setX(Math.max(12, Math.min(from + at.x, document.documentElement.clientWidth - el.offsetWidth - 12)) - from);
  }, [at.x]);
  // The pencil case and the keyboard of a phone take room below. A field that arrives, or grows, is brought into sight again.
  useEffect(() => {
    if (!wide) return;
    const size = new ResizeObserver(() => box.current?.scrollIntoView({ block: "nearest", behavior: "instant" }));
    size.observe(box.current!);
    return () => size.disconnect();
  }, [wide]);
  return (
    <div ref={box} className="remark__box" data-wide={wide || undefined} data-quiet={quiet || undefined} role={wide ? "dialog" : "group"} aria-label={wide ? "Your comment" : "Your highlight"} style={{ left: x, top: at.y }}>
      {children}
    </div>
  );
}
