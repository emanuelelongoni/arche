"use client";

import { useMemo, useState } from "react";
import { inkOf } from "../../lib/handwriting/lines";
import { markedUp, mendsMaths, type Kind, type Part } from "../../lib/study/marked";
import { dispute, type Outcome, type Review as Told } from "../../lib/study/review";
import type { Written } from "../../lib/study/store";
import { wordsToHtml } from "../../lib/study/words";
import { HandView } from "./Pad";

const SAYS: Record<Outcome, string> = {
  none: "No fault found. That does not prove that there is none.",
  gap: "Something seems to be missing.",
  error: "Something seems to be wrong.",
  unsure: "The review could not judge this answer.",
};
const KIND: Record<Kind, string> = { error: "Error", gap: "Gap", unclear: "Unclear", slip: "Slip" };

/** Struck out in the reader's words, and mended above them. */
const Slip = ({ was, now }: { was: string; now: string }) => (
  <ruby className="slip">
    <span className="sr">Slip: </span>
    {was ? <del dangerouslySetInnerHTML={{ __html: was }} /> : <span className="redpen">‸</span>}
    <rt className="redpen">{now && <ins style={{ textDecoration: "none" }} dangerouslySetInnerHTML={{ __html: now }} />}</rt>
  </ruby>
);

/**
 * The answer given back with a teacher's marks on it. Everything the model said is set as words and
 * formulas, never as HTML. The foot is in print, since a hand must not hide that a machine wrote this.
 */
export function Review({ review, now, answer }: { review: Told; /** The answer as it stands now, in words. */ now: string; answer: Written }) {
  const [disputed, setDisputed] = useState(review.disputed);
  const { remarks, source } = review;
  const { blocks, atEnd } = useMemo(() => markedUp(source, remarks, answer), [source, remarks, answer]);
  // Numbered in the order in which they stand on the paper, and only where there are several.
  const order = [...blocks.flatMap((b) => (b.type === "ink" ? b.notes : b.parts.flatMap((p) => (p.type === "note" ? [p.of] : [])))), ...atEnd];
  const Number = ({ of }: { of: number }) => (order.length > 1 ? <span className="redpen paper__no">{order.indexOf(of) + 1}</span> : null);

  const Note = ({ of, quoted, end }: { of: number; quoted?: boolean; end?: boolean }) => (
    <span role="note" className={`redpen paper__note${end ? " paper__note--end" : ""}`}>
      <span className="sr">{KIND[remarks[of].kind]}: </span>
      <Number of={of} />
      {quoted && <span className="paper__quote" dangerouslySetInnerHTML={{ __html: wordsToHtml(remarks[of].quote) }} />}
      <span dangerouslySetInnerHTML={{ __html: wordsToHtml(remarks[of].text) }} />
    </span>
  );
  const show = (p: Part, i: number) => {
    if (p.type === "words") return <span key={i} className={p.mark ? `mark mark--${p.mark}` : undefined} dangerouslySetInnerHTML={{ __html: p.html }} />;
    if (p.type === "slip") return <Slip key={i} {...p} />;
    const sign = { gap: "‸", unclear: "?", error: "", slip: "" }[remarks[p.of].kind];
    return (
      <span key={i}>
        {sign && <span className="redpen paper__sign" aria-hidden="true">{sign}</span>}
        <Number of={p.of} />
        <Note of={p.of} />
      </span>
    );
  };

  return (
    <section className="review" aria-label="Review">
      <div className="review__in">
        <p className="review__says redpen">
          {review.outcome === "none" && remarks.some(mendsMaths)
            ? "Look at what is mended in the mathematics. Was it only a slip of the pen? No other fault found, which does not prove that there is none."
            : review.outcome === "none" && remarks.length
              ? "Only small things. No fault found, which does not prove that there is none."
              : SAYS[review.outcome]}
          {source !== now && " You have changed your answer since."}
        </p>
        {remarks.length > 0 && (
          <div className="paper">
            {blocks.map((b, i) =>
              b.type === "words" ? (
                <div key={i} className="paper__p">
                  {b.parts.map(show)}
                </div>
              ) : (
                <div key={i} className="paper__p paper__ink">
                  {/* Where in the line a passage stands is not known, so the line is marked and the note quotes it. */}
                  {b.notes.map((of) => <Note key={of} of={of} quoted />)}
                  <span className={b.mark ? `mark mark--${b.mark}` : undefined}>
                    <HandView hand={answer.hand!} only={inkOf(answer.hand!, [b.line])} label={b.line.text || "Handwriting"} />
                  </span>
                  {b.slips.map((s, n) => <Slip key={n} {...s} />)}
                </div>
              ),
            )}
          </div>
        )}
        {atEnd.map((of) => <Note key={of} of={of} end />)}
        <p className="review__foot">
          Written by a machine, which can be wrong.{" "}
          {disputed ? (
            "You disagreed. That is kept with the review."
          ) : (
            <button type="button" className="btn" onClick={() => void dispute(review.id).then(setDisputed, () => {})}>
              I disagree
            </button>
          )}
        </p>
      </div>
    </section>
  );
}
