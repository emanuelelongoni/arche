"use client";

import dynamic from "next/dynamic";
import { useMemo, useRef, useState } from "react";
import type { Written } from "../../lib/study/store";
import { hasPencil } from "../../lib/study/tool";
import { COMMON, FORMS, KEYBOARD, pieceToHtml, typedAs } from "../../lib/study/words";
import { Pad } from "./Pad";
import type { TypedHandle } from "./Typed";

const Typed = dynamic(() => import("./Typed"), { ssr: false, loading: () => <div className="typed typed--wait" /> });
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
  const [byHand, setByHand] = useState(() => !value.source.trim() && (!!value.hand || (!small && hasPencil())));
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
        <Pad hand={value.hand} size={small ? "line" : size} onChange={(hand) => onChange({ ...value, hand })} />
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
