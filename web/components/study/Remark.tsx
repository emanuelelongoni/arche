"use client";

import { useMemo } from "react";
import type { Mark, Written } from "../../lib/study/store";
import { wordsToHtml } from "../../lib/study/words";
import { MathField } from "./MathField";
import { HandView } from "./Pad";

/** The words of a comment, to read or to write. Fetched when a comment is opened, since the field and KaTeX are heavy. */
export function Remark({ mark: m, writing, onWrite, onChange, onDone }: { mark: Mark; writing: boolean; onWrite: () => void; onChange: (w: Written) => void; onDone: () => void }) {
  const html = useMemo(() => wordsToHtml(m.source), [m.source]);
  if (writing) return <MathField small focus value={m} placeholder="A comment" label="Your comment. Mathematics may be typed as LaTeX or with symbols." onChange={onChange} onDone={onDone} />;
  return (
    <div className="card__text" role="button" tabIndex={0} aria-label="Change this comment" onClick={onWrite} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), onWrite())}>
      {m.source.trim() && <div dangerouslySetInnerHTML={{ __html: html }} />}
      {m.hand && <HandView hand={m.hand} />}
    </div>
  );
}
