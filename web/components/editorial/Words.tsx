"use client";

import { useEffect, useState } from "react";

/** Words with the formulas between dollar signs set. KaTeX is fetched only where there is a formula. */
export function Words({ of, inline }: { of: string; inline?: boolean }) {
  const [html, set] = useState<string | null>(null);
  useEffect(() => {
    set(null);
    if (!/\$[^$]+\$/.test(of)) return;
    let live = true;
    void import("../../lib/study/words").then((w) => live && set(w.wordsToHtml(of)), () => {});
    return () => void (live = false);
  }, [of]);
  const Tag = inline ? "span" : "div";
  // wordsToHtml escapes what was typed: it is the renderer for readers' words.
  return html === null ? <Tag style={{ whiteSpace: inline ? undefined : "pre-wrap" }}>{of}</Tag> : <Tag dangerouslySetInnerHTML={{ __html: html }} />;
}
