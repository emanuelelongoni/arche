"use client";

import { useEffect, useState } from "react";
import { usePaper } from "../lib/study/store";
import { Bubble } from "./Drill";
import { Html } from "./Html";

/** A question answered by yes or no in the middle of the text. What there is to say opens when one has answered. */
export function YesNo({ answer, html }: { answer: boolean; html: string }) {
  const [over, set] = useState(false);
  return (
    <div data-study="">
      <Bubble answer={answer ? 0 : 1} onAnswer={() => set(true)} />
      <div aria-live="polite">{over && <Html className="pause__answer" html={html} />}</div>
    </div>
  );
}

/** What the reader wrote earlier on the page, shown to them again. Nothing, if they wrote nothing. */
export function Recall({ id, title, html }: { id: string; title: string; html: string }) {
  const [paper] = usePaper(`answer:${id}`, title);
  const source = paper?.answer?.source.trim() ?? "";
  const [said, set] = useState("");
  useEffect(() => {
    if (source) void import("../lib/study/words").then((w) => set(w.wordsToHtml(source)));
    else set("");
  }, [source]);
  if (!said) return null;
  return (
    <div className="recall">
      <Html html={html} />
      <blockquote dangerouslySetInnerHTML={{ __html: said }} />
    </div>
  );
}
