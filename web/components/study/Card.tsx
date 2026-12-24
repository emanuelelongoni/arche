"use client";

import { useEffect, useMemo, useRef, useState, type PointerEvent as Press } from "react";
import { boundsOf, INK, outline } from "../../lib/study/ink";
import { load, useAll, type Paper, type Thing } from "../../lib/study/store";
import { wordsToHtml } from "../../lib/study/words";
import { MathField } from "./MathField";
import { OBJECTS } from "./objects";
import { HandView } from "./Pad";

/** A whiteboard seen from far away. */
export function Thumb({ paper }: { paper: Paper }) {
  const parts = useMemo(() => {
    const b = boundsOf(paper.strokes);
    const xs = [...(b ? [b.x, b.x + b.w] : []), ...paper.things.flatMap((t) => [t.x, t.x + (t.type === "object" ? 460 : 220)])];
    const ys = [...(b ? [b.y, b.y + b.h] : []), ...paper.things.flatMap((t) => [t.y, t.y + (t.type === "object" ? 460 : t.type === "board" ? 150 : 60)])];
    if (!xs.length) return null;
    const [x, y] = [Math.min(...xs) - 20, Math.min(...ys) - 20];
    return { box: [x, y, Math.max(...xs) - x + 20, Math.max(...ys) - y + 20], ink: paper.strokes.map((s) => ({ d: outline(s.pts, s.size, s.tool), s })) };
  }, [paper]);
  if (!parts) return <span className="thumb thumb--empty" aria-hidden="true" />;
  const wide = parts.box[2] / 220;
  return (
    <svg className="thumb" viewBox={parts.box.join(" ")} aria-hidden="true">
      {paper.things.map((t) => (
        <rect key={t.id} x={t.x} y={t.y} width={t.type === "object" ? 460 : 200} height={t.type === "object" ? 460 : t.type === "board" ? 125 : 46} rx={8} style={{ strokeWidth: wide }} />
      ))}
      {parts.ink.map(({ d, s }) => (
        <path key={s.id} d={d} style={{ fill: INK[s.ink], opacity: s.tool === "marker" ? 0.22 : 1 }} stroke={INK[s.ink]} strokeWidth={s.tool === "marker" ? 0 : wide * 0.6} />
      ))}
    </svg>
  );
}

function BoardCard({ id, open }: { id: string; open: (href: string) => void }) {
  const [paper, set] = useState<Paper | null | undefined>(null);
  const papers = useAll();
  useEffect(() => void load(id).then(set), [id, papers]);
  if (paper === undefined) return <p className="card__gone">This whiteboard was thrown away.</p>;
  return (
    <button type="button" className="card__board" onClick={() => open(`/board/${id.slice(6)}`)}>
      {paper && <Thumb paper={paper} />}
      <span>{paper?.title ?? ""}</span>
    </button>
  );
}

/** Something placed on a page or a whiteboard: a note, a whiteboard, a link or a live object. */
export function Card(p: {
  thing: Thing;
  editing: boolean;
  onEdit: (yes: boolean) => void;
  hold: (el: HTMLDivElement | null) => void;
  scale: () => number;
  onChange: (more: Partial<Thing>, remember: boolean) => void;
  onRemove: () => void;
  open: (href: string) => void;
}) {
  const { thing: t } = p;
  const drag = useRef<{ x: number; y: number; tx: number; ty: number; moved: boolean } | null>(null);
  const box = useRef<HTMLDivElement>(null);
  // A click elsewhere ends the writing of a note.
  useEffect(() => {
    if (!p.editing) return;
    const away = (e: PointerEvent) => !box.current?.contains(e.target as Node) && p.onEdit(false);
    const wait = setTimeout(() => addEventListener("pointerdown", away, true), 0);
    return () => (clearTimeout(wait), removeEventListener("pointerdown", away, true));
  });
  const down = (e: Press) => {
    if (p.editing || (e.target as Element).closest("select, .pairs button, .card__acts")) return;
    drag.current = { x: e.clientX, y: e.clientY, tx: t.x, ty: t.y, moved: false };
  };
  const move = (e: Press) => {
    const d = drag.current;
    if (!d || !e.buttons) return;
    if (!d.moved && Math.hypot(e.clientX - d.x, e.clientY - d.y) < 5) return;
    if (!d.moved) box.current!.setPointerCapture(e.pointerId);
    const k = p.scale();
    p.onChange({ x: d.tx + (e.clientX - d.x) / k, y: d.ty + (e.clientY - d.y) / k }, !d.moved);
    d.moved = true;
  };
  const html = useMemo(() => (t.type === "text" ? wordsToHtml(t.source) : ""), [t]);
  return (
    <div
      ref={(el) => {
        box.current = el;
        p.hold(el);
      }}
      className={`card card--${t.type}`}
      data-study=""
      data-editing={p.editing || undefined}
      style={t.type === "object" ? { width: OBJECTS[t.name]?.width } : undefined}
      onPointerDown={down}
      onPointerMove={move}
      onKeyDown={(e) => {
        if (p.editing || (e.key !== "Delete" && e.key !== "Backspace") || (e.target as Element).closest("input, select, textarea")) return;
        e.preventDefault();
        p.onRemove();
      }}
      onClickCapture={(e) => {
        // The end of a drag is not a click.
        if (drag.current?.moved) e.stopPropagation(), e.preventDefault();
        drag.current = null;
      }}
    >
      {t.type === "text" &&
        (p.editing ? (
          <MathField small focus value={t} placeholder="A note" onChange={(w) => p.onChange(w, false)} onDone={() => p.onEdit(false)} />
        ) : (
          <div className="card__text" role="button" tabIndex={0} aria-label="Change this note" onClick={() => p.onEdit(true)} onKeyDown={(e) => e.key === "Enter" && (e.preventDefault(), p.onEdit(true))}>
            {t.source.trim() && <div dangerouslySetInnerHTML={{ __html: html }} />}
            {t.hand && <HandView hand={t.hand} />}
          </div>
        ))}
      {t.type === "board" && <BoardCard id={t.board} open={p.open} />}
      {t.type === "link" && (
        <a className="card__link" href={t.href} draggable={false} onClick={(e) => !e.metaKey && !e.ctrlKey && (e.preventDefault(), p.open(t.href))}>
          <small>{t.kind}</small>
          {t.title}
        </a>
      )}
      {t.type === "object" && (OBJECTS[t.name]?.show(t.state, (state) => p.onChange({ state } as Partial<Thing>, false)) ?? <p>This object is not known here.</p>)}
      <span className="card__acts">
        <button type="button" onClick={p.onRemove} aria-label="Remove" title="Remove">
          <svg viewBox="0 0 24 24" width="15" height="15" aria-hidden="true">
            <path d="M6 6l12 12M18 6L6 18" />
          </svg>
        </button>
      </span>
    </div>
  );
}
