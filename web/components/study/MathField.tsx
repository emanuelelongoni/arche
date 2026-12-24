"use client";

import dynamic from "next/dynamic";
import { useMemo, useRef, useState, type PointerEvent as Press } from "react";
import { outline } from "../../lib/study/ink";
import type { Hand, Pt, Written } from "../../lib/study/store";
import { COMMON, FORMS, KEYBOARD, pieceToHtml, typedAs } from "../../lib/study/words";
import type { TypedHandle } from "./Typed";

const Typed = dynamic(() => import("./Typed"), { ssr: false, loading: () => <div className="typed typed--wait" /> });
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

/** How much room an answer is given: a line, a few sentences, or a whole proof. */
export type Size = "line" | "short" | "proof";
const LINES = { line: 1, short: 3, proof: 6 };

const setForm = (tex: string) => ({ __html: pieceToHtml({ tex, display: false }) ?? "" });

/** The one field for words and mathematics, typed or by hand: under a problem, in a note, wherever something is asked. */
export function MathField({
  value,
  onChange,
  size = "short",
  signs = [],
  placeholder,
  label = "Your words. Mathematics may be typed as LaTeX or with symbols.",
  focus,
  small,
  onDone,
}: {
  value: Written;
  onChange: (w: Written) => void;
  size?: Size;
  /** The signs the question uses, which stand first on the keyboard. */
  signs?: string[];
  placeholder?: string;
  label?: string;
  focus?: boolean;
  small?: boolean;
  onDone?: () => void;
}) {
  const [byHand, setByHand] = useState(!value.source && !!value.hand);
  const [more, setMore] = useState(false);
  const typed = useRef<TypedHandle | null>(null);
  const first = useMemo(() => [...new Set([...signs, ...COMMON])].slice(0, small ? 11 : 16), [signs, small]);
  const key = (s: string) => (
    // The field keeps the caret while a sign is pressed.
    <button key={s} type="button" title={typedAs(s) ? `${s}  or type ${typedAs(s)}` : s} onPointerDown={(e) => e.preventDefault()} onClick={() => typed.current?.sign(s)}>
      {s}
    </button>
  );
  const some = { typed: !!value.source.trim(), hand: !!value.hand?.strokes.length };
  return (
    <div className="mathfield" data-small={small || undefined}>
      <div className="mathfield__ways" role="group" aria-label="How to write">
        <button type="button" aria-pressed={!byHand} onClick={() => setByHand(false)}>
          Type{byHand && some.typed && <i title="Something is typed too"> ·</i>}
        </button>
        <button type="button" aria-pressed={byHand} onClick={() => setByHand(true)}>
          By hand{!byHand && some.hand && <i title="Something is written by hand too"> ·</i>}
        </button>
      </div>
      {byHand ? (
        <Pad hand={value.hand} onChange={(hand) => onChange({ ...value, hand })} />
      ) : (
        <>
          <Typed value={value.source} onChange={(source) => onChange({ ...value, source })} onDone={onDone} placeholder={placeholder ?? "Words, and mathematics as $x \\in G$ or x ∈ G"} label={label} focus={focus} lines={LINES[small ? "line" : size]} hold={typed} />
          <div className="mathfield__signs" role="group" aria-label="Symbols">
            {first.map(key)}
            <button type="button" className="mathfield__more" aria-expanded={more} onPointerDown={(e) => e.preventDefault()} onClick={() => setMore(!more)}>
              {more ? "Fewer" : "More"}
            </button>
          </div>
          {more && (
            <div className="mathfield__board" onPointerDown={(e) => e.preventDefault()}>
              <div role="group" aria-label="Forms">
                {FORMS.map((f) => (
                  <button key={f.name} type="button" aria-label={f.name} title={f.name} onClick={() => typed.current?.form(f.tex)} dangerouslySetInnerHTML={setForm(f.show)} />
                ))}
              </div>
              {KEYBOARD.map(([name, list]) => (
                <div key={name} role="group" aria-label={name} title={name}>
                  {list.map(key)}
                </div>
              ))}
            </div>
          )}
        </>
      )}
    </div>
  );
}
