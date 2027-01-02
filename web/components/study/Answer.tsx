"use client";

import { useEffect, useRef, useState } from "react";
import { usePaper } from "../../lib/study/store";
import type { Size } from "./MathField";
import { AnswerPlace, answering } from "./parts";

/**
 * A place for the reader's own answer, under anything that asks for one. It is kept as
 * "answer:<id>", so the id must never change: that of the atom or reading, and "/" with a short
 * name where one of them asks several things or asks one with changing numbers.
 */
export function Answer({ id, title, size = "proof", signs, question, name = "solution", unfolded = false, review = true }: { id: string; title: string; size?: Size; signs?: string[]; /** The question in words, only where it is made on the spot and cannot be found by its id. */ question?: string; name?: string; /** Whether the field is in sight from the start. */ unfolded?: boolean; /** Whether a review can be asked for here. */ review?: boolean }) {
  const [paper, change] = usePaper(`answer:${id}`, title);
  // The field, KaTeX and the rest are a third of all the scripts, and most answers on a page are never opened.
  const [times, open] = useState(unfolded ? 1 : 0);
  const box = useRef<HTMLDetailsElement>(null);
  // Somebody may open it before the page has woken up.
  useEffect(() => {
    if (box.current?.open) open((n) => n || 1);
  }, []);
  const some = !!paper?.answer?.source.trim() || !!paper?.answer?.hand?.strokes.length;
  return (
    <details ref={box} className="answer" open={unfolded || undefined} onToggle={(e) => e.currentTarget.open && open((n) => n + 1)}>
      <summary onPointerEnter={answering} onFocus={answering}>
        {some ? `Your ${name}` : `Write your ${name}`}
      </summary>
      {paper && times > 0 && <AnswerPlace.Show id={id} title={title} size={size} signs={signs} question={question} name={name} paper={paper} change={change} times={times} review={review} />}
    </details>
  );
}
