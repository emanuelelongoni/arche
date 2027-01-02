"use client";

import Link from "next/link";
import { useMemo, useRef, useState, type CSSProperties, type KeyboardEvent, type PointerEvent } from "react";
import type { Stripes as Rows } from "../../lib/faces/data";
import { useData } from "./parts";
import "./stripes.css";

const PAINT = ["#e8a08c", "#5aa6b8", "#f3e3c3", "#c9a227", "#7fb7a6", "#d9744f", "#a9b8dd", "#93a357", "#f0c0c4"];

/** The colours of a row: no two neighbours alike, and another beginning in each. */
function paints(many: number, row: number) {
  const out: number[] = [];
  for (let i = 0; i < many; i++) {
    let k = (row * 2 + i * 4 + ((i * i) % 5)) % PAINT.length;
    while (out.slice(-2).includes(k)) k = (k + 1) % PAINT.length;
    out.push(k);
  }
  return out;
}

/** One subject. One of its stripes is always open and says which family it is. */
function Row({ of: { title, families }, colours, first }: { of: Rows[number]; colours: number[]; first: number }) {
  const last = families.length - 1;
  const [open, set] = useState(first);
  const held = useRef<{ id: number; x: number; y: number; from: number; moved: boolean } | null>(null);
  const go = (i: number) => set(Math.max(0, Math.min(last, i)));
  const key = (e: KeyboardEvent) => {
    const to = { ArrowRight: open + 1, ArrowUp: open + 1, ArrowLeft: open - 1, ArrowDown: open - 1, Home: 0, End: last }[e.key];
    if (to === undefined || e.altKey || e.ctrlKey || e.metaKey) return;
    e.preventDefault();
    go(to);
  };
  const stripe = (e: PointerEvent) => (e.target as Element).closest<HTMLElement>("[data-i]");
  return (
    <div
      className="stripes__row"
      onPointerDown={(e) => {
        const s = stripe(e);
        if (s && e.button === 0) held.current = { id: e.pointerId, x: e.clientX, y: e.clientY, from: Number(s.dataset.i), moved: false };
      }}
      onPointerMove={(e) => {
        const h = held.current;
        if (e.pointerId !== h?.id) return;
        // Let go somewhere else.
        if (!e.buttons) return void (held.current = null);
        if (!h.moved && Math.abs(e.clientX - h.x) > 6) {
          h.moved = true;
          e.currentTarget.setPointerCapture(e.pointerId);
        }
        // A finger that moves on goes through the stripes one by one, however thin they are.
        if (h.moved) go(h.from + Math.round((e.clientX - h.x) / Math.max(7, e.currentTarget.clientWidth / families.length)));
      }}
      // Not when the finger is lifted: the click that comes after that would meet the link of the stripe that has just opened.
      onClick={() => {
        const h = held.current;
        held.current = null;
        if (h && !h.moved) go(h.from);
      }}
      onPointerCancel={() => (held.current = null)}
    >
      <span className="stripes__key" role="slider" tabIndex={0} aria-label={title} aria-valuemin={1} aria-valuemax={families.length} aria-valuenow={open + 1} aria-valuetext={families[open].title} onKeyDown={key} />
      {families.map((f, i) => (
        <span key={f.name} data-i={i} data-open={i === open || undefined} style={{ "--many": f.many, background: PAINT[colours[i]] } as CSSProperties}>
          {i === open && (
            <Link href={`/family/${f.name}`} prefetch={false} draggable={false}>
              <small>{title}</small>
              {f.title}
            </Link>
          )}
        </span>
      ))}
    </div>
  );
}

/** The whole catalogue as cloth: a row for each subject, and in it a stripe for each family. */
export default function Stripes() {
  const rows = useData<Rows>("stripes");
  const cloth = useMemo(() => {
    let above = -1;
    return (rows ?? []).map(({ families }, row) => {
      const colours = paints(families.length, row);
      // The open stripes of two rows that meet are not alike.
      let first = (row * 7 + 3) % families.length;
      while (colours[first] === above) first = (first + 1) % families.length;
      above = colours[first];
      return { colours, first };
    });
  }, [rows]);
  if (!rows) return null;
  return (
    <div className="stripes">
      {rows.map((r, i) => (
        <Row key={r.title} of={r} {...cloth[i]} />
      ))}
    </div>
  );
}
