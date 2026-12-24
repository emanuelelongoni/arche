"use client";

import { usePathname } from "next/navigation";
import { useState } from "react";
import { review } from "../../lib/study/review";
import { usePaper, type Ask } from "../../lib/study/store";
import { MathField, type Size } from "./MathField";

/**
 * A place for the reader's own answer, under anything that asks for one. It is kept as
 * "answer:<id>", so the id must never change: that of the atom or reading, and "/" with a short
 * name where one of them asks several things or asks one with changing numbers.
 */
export function Answer({ id, title, size = "proof", signs, question, name = "solution" }: { id: string; title: string; size?: Size; signs?: string[]; /** The question in words, only where it is made on the spot and cannot be found by its id. */ question?: string; name?: string }) {
  const [paper, change] = usePaper(`answer:${id}`, title);
  const page = usePathname();
  const [told, setTold] = useState("");
  const [asked, setAsked] = useState(false);
  const answer = paper?.answer ?? { source: "", hand: null };
  const some = !!answer.source.trim() || !!answer.hand?.strokes.length;
  const ask: Ask = { page, size, ...(question ? { question } : {}) };
  const send = async () => {
    setAsked(true);
    try {
      const r = await review({ id, ...ask, ...answer });
      setTold(r.status === "not-connected" ? `Reviews are not connected yet. Your ${name} is kept, and you will find it on your desk.` : (r.reading ?? ""));
    } catch {
      setTold(`The review could not be asked for. Your ${name} is kept.`);
    }
    setAsked(false);
  };
  return (
    <details className="answer">
      <summary>{some ? `Your ${name}` : `Write your ${name}`}</summary>
      {paper && (
        <div data-study="">
          <MathField value={answer} size={size} signs={signs} onChange={(a) => (setTold(""), change((p) => ({ ...p, title, answer: a, ask })))} />
          <p className="answer__acts">
            <button type="button" className="btn" disabled={!some || asked} onClick={() => void send()}>
              Ask for a review
            </button>
            <span role="status">{told || (some ? "Kept as you write." : "")}</span>
          </p>
        </div>
      )}
    </details>
  );
}
