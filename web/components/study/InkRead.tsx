"use client";

import dynamic from "next/dynamic";
import { useRef, useState } from "react";
import { inkOf, isRead } from "../../lib/handwriting/lines";
import type { Hand, ReadLine } from "../../lib/study/store";
import { wordsToHtml } from "../../lib/study/words";
import { HandView } from "./Pad";
import type { TypedHandle } from "./Typed";

const Typed = dynamic(() => import("./Typed"), { ssr: false });

function Line({ hand, line, n, onChange }: { hand: Hand; line: ReadLine; n: number; onChange: (l: ReadLine) => void }) {
  const [open, setOpen] = useState(false);
  const hold = useRef<TypedHandle | null>(null);
  const ink = inkOf(hand, [line]);
  return (
    <li data-unsure={line.unsure || undefined}>
      {ink.length > 0 && <HandView hand={hand} only={ink} label={`Line ${n} of your handwriting`} />}
      {open ? (
        <div onBlur={(e) => e.currentTarget.contains(e.relatedTarget) || setOpen(false)}>
          <Typed value={line.text} onChange={(text) => onChange({ ...line, text, unsure: false })} onDone={() => setOpen(false)} placeholder="What stands here" label={`Line ${n}, in words and LaTeX`} focus lines={1} hold={hold} />
        </div>
      ) : (
        <button type="button" className="inkread__text" title="Change this line" onClick={() => setOpen(true)}>
          {line.text.trim() ? <span dangerouslySetInnerHTML={{ __html: wordsToHtml(line.text) }} /> : <i>Left out</i>}
        </button>
      )}
      {line.unsure && (
        <p>
          {line.text.trim() ? "Not sure of this line." : "Nothing was read here."}
          {line.other && (
            <>
              {" Perhaps: "}
              <button type="button" className="inkread__other" onClick={() => onChange({ ...line, text: line.other, other: line.text, unsure: false })} dangerouslySetInnerHTML={{ __html: wordsToHtml(line.other) }} />
            </>
          )}
        </p>
      )}
    </li>
  );
}

/** What was read in the reader's handwriting, each line under its ink, for the reader to put right and to confirm. */
export function InkRead({ hand, onChange }: { hand: Hand; onChange: (h: Hand) => void }) {
  const { read } = hand;
  if (!read || !hand.strokes.length) return null;
  const current = isRead(hand);
  const change = (i: number, l: ReadLine) => onChange({ ...hand, read: { checked: false, lines: read.lines.map((o, j) => (j === i ? l : o)) } });
  const list = (
    <ol className="inkread__lines">
      {read.lines.map((l, i) => (
        <Line key={i} hand={hand} line={l} n={i + 1} onChange={(x) => change(i, x)} />
      ))}
    </ol>
  );
  if (!current) return <p className="answer__note">Your handwriting has changed since it was read.</p>;
  if (read.checked)
    return (
      <details className="inkread">
        <summary>Your handwriting in words</summary>
        {list}
      </details>
    );
  return (
    <section className="inkread" aria-label="What was read">
      <p>Is this what you wrote? Compare each line with your writing, and press a line to change it. A machine tends to put right what was written wrong, so look for that too.</p>
      {list}
      <button type="button" className="btn" onClick={() => onChange({ ...hand, read: { ...read, checked: true, lines: read.lines.map((l) => ({ ...l, unsure: false })) } })}>
        This is what I wrote
      </button>
    </section>
  );
}
