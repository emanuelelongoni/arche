"use client";

import { useEffect, useLayoutEffect, useMemo, useRef, useState, type PointerEvent as Press } from "react";
import { outline } from "../../lib/study/ink";
import type { Hand, Pt, Written } from "../../lib/study/store";
import { asTyped, hasMath, wordsToHtml } from "../../lib/study/words";

const SIGNS = ["∈", "⊆", "∩", "⁻¹", "·", "≤", "≅", "→", "↦", "⇔", "∀", "∃", "⟨", "⟩"];
const BLANK: Hand = { strokes: [], width: 640, height: 220 };

/** Ruled paper to write on by hand. It grows as it fills. */
export function Pad({ hand, onChange }: { hand: Hand | null; onChange: (h: Hand | null) => void }) {
  const h = hand ?? BLANK;
  const svg = useRef<SVGSVGElement>(null);
  const live = useRef<Pt[] | null>(null);
  const [now, setNow] = useState<Pt[] | null>(null);
  const [pencil, setPencil] = useState(false);
  const at = (e: { clientX: number; clientY: number; pressure: number; pointerType: string }): Pt => {
    const b = svg.current!.getBoundingClientRect();
    const k = h.width / b.width;
    return [(e.clientX - b.left) * k, (e.clientY - b.top) * k, e.pointerType === "pen" ? e.pressure : 0.5];
  };
  const down = (e: Press) => {
    if (e.button || (pencil && e.pointerType === "touch")) return;
    if (e.pointerType === "pen") setPencil(true);
    svg.current!.setPointerCapture(e.pointerId);
    setNow((live.current = [at(e)]));
  };
  const move = (e: Press) => {
    if (!live.current) return;
    const more = e.nativeEvent.getCoalescedEvents?.() ?? [];
    live.current = [...live.current, ...(more.length ? more : [e.nativeEvent]).map(at)];
    setNow(live.current);
  };
  const up = () => {
    const pts = live.current;
    if (!pts) return;
    live.current = null;
    setNow(null);
    const low = Math.max(...pts.map((p) => p[1]));
    onChange({ ...h, strokes: [...h.strokes, pts], height: low > h.height - 60 ? h.height + 120 : h.height });
  };
  const ink = useMemo(() => h.strokes.map((s) => outline(s, 3.4)), [h.strokes]);
  return (
    <div className="pad" data-study="">
      <svg ref={svg} viewBox={`0 0 ${h.width} ${h.height}`} role="img" aria-label="Space to write by hand" onPointerDown={down} onPointerMove={move} onPointerUp={up} onPointerCancel={up}>
        {Array.from({ length: Math.floor(h.height / 44) }, (_, i) => (
          <path key={i} className="pad__rule" d={`M12 ${(i + 1) * 44}H${h.width - 12}`} />
        ))}
        {ink.map((d, i) => (
          <path key={i} d={d} />
        ))}
        {now && <path d={outline(now, 3.4, "pen", false)} />}
      </svg>
      {h.strokes.length > 0 && (
        <p className="pad__acts">
          <button type="button" onClick={() => onChange(h.strokes.length > 1 ? { ...h, strokes: h.strokes.slice(0, -1) } : null)}>
            Undo
          </button>
          <button type="button" onClick={() => onChange(null)}>
            Clear
          </button>
        </p>
      )}
    </div>
  );
}

/** What was written by hand, to look at. */
export function HandView({ hand }: { hand: Hand }) {
  const low = Math.max(...hand.strokes.flat().map((p) => p[1]), 40) + 14;
  return (
    <svg className="handview" viewBox={`0 0 ${hand.width} ${low}`} role="img" aria-label="Handwriting">
      {hand.strokes.map((s, i) => (
        <path key={i} d={outline(s, 3.4)} />
      ))}
    </svg>
  );
}

/** Words and mathematics, typed or by hand. */
export function MathField({ value, onChange, placeholder, focus, small, onDone }: { value: Written; onChange: (w: Written) => void; placeholder?: string; focus?: boolean; small?: boolean; onDone?: () => void }) {
  const area = useRef<HTMLTextAreaElement>(null);
  const [byHand, setByHand] = useState(!value.source && !!value.hand);
  useEffect(() => {
    if (focus) area.current?.focus({ preventScroll: true });
  }, [focus]);
  // The box is as tall as what is in it.
  useEffect(() => {
    const a = area.current;
    if (!a) return;
    a.style.height = "0";
    a.style.height = `${a.scrollHeight + 2}px`;
  }, [value.source, byHand]);

  const wanted = useRef<number | null>(null);
  useLayoutEffect(() => {
    if (wanted.current === null) return;
    area.current?.focus({ preventScroll: true });
    area.current?.setSelectionRange(wanted.current, wanted.current);
    wanted.current = null;
  }, [value.source]);
  const put = (text: string, caret: number) => {
    wanted.current = caret;
    onChange({ ...value, source: text });
  };
  const insert = (sign: string) => {
    const a = area.current!;
    const start = a.selectionStart;
    put(value.source.slice(0, start) + sign + value.source.slice(a.selectionEnd), start + sign.length);
  };
  const shown = useMemo(() => (hasMath(value.source) ? wordsToHtml(value.source) : ""), [value.source]);
  return (
    <div className="mathfield" data-small={small || undefined}>
      <div className="mathfield__ways" role="group" aria-label="How to write">
        <button type="button" aria-pressed={!byHand} onClick={() => setByHand(false)}>
          Type
        </button>
        <button type="button" aria-pressed={byHand} onClick={() => setByHand(true)}>
          By hand
        </button>
      </div>
      {byHand ? (
        <Pad hand={value.hand} onChange={(hand) => onChange({ ...value, hand })} />
      ) : (
        <>
          <textarea
            ref={area}
            rows={small ? 1 : 3}
            value={value.source}
            placeholder={placeholder ?? "If h ∈ H and h^-1 k ∈ K, then …"}
            aria-label="Your words. Mathematics may be typed as LaTeX or with symbols."
            spellCheck={false}
            onChange={(e) => {
              const turned = asTyped(e.target.value, e.target.selectionStart);
              if (turned) put(turned.text, turned.caret);
              else onChange({ ...value, source: e.target.value });
            }}
            onKeyDown={(e) => {
              if (onDone && (e.key === "Escape" || (e.key === "Enter" && (e.metaKey || e.ctrlKey)))) {
                e.preventDefault();
                e.stopPropagation();
                onDone();
              }
            }}
          />
          <div className="mathfield__signs" role="group" aria-label="Symbols">
            {SIGNS.map((s) => (
              <button key={s} type="button" onPointerDown={(e) => e.preventDefault()} onClick={() => insert(s)}>
                {s}
              </button>
            ))}
          </div>
          {shown && <div className="mathfield__shown" aria-hidden="true" dangerouslySetInnerHTML={{ __html: shown }} />}
        </>
      )}
    </div>
  );
}
