"use client";

import { useState } from "react";
import { review } from "../../lib/study/review";
import { usePaper } from "../../lib/study/store";
import { MathField } from "./MathField";

/** A place under a problem for the reader's own solution. */
export function Answer({ problem, title }: { problem: string; title: string }) {
  const [paper, change] = usePaper(`answer:${problem}`, title);
  const [told, setTold] = useState("");
  const [asked, setAsked] = useState(false);
  const answer = paper?.answer ?? { source: "", hand: null };
  const some = !!answer.source.trim() || !!answer.hand?.strokes.length;
  const ask = async () => {
    setAsked(true);
    try {
      const r = await review({ problem, ...answer });
      setTold(r.status === "not-connected" ? "Reviews are not connected yet. Your solution is kept, and you will find it on your desk." : (r.reading ?? ""));
    } catch {
      setTold("The review could not be asked for. Your solution is kept.");
    }
    setAsked(false);
  };
  return (
    <details className="answer">
      <summary>{some ? "Your solution" : "Write your solution"}</summary>
      {paper && (
        <div data-study="">
          <MathField value={answer} onChange={(a) => (setTold(""), change((p) => ({ ...p, title, answer: a })))} />
          <p className="answer__acts">
            <button type="button" className="btn" disabled={!some || asked} onClick={ask}>
              Ask for a review
            </button>
            <span role="status">{told || (some ? "Kept as you write." : "")}</span>
          </p>
        </div>
      )}
    </details>
  );
}
