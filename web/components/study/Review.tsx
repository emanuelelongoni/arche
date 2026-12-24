"use client";

import { useState } from "react";
import { dispute, type Outcome, type Review as Told } from "../../lib/study/review";
import { wordsToHtml } from "../../lib/study/words";

const SAYS: Record<Outcome, string> = {
  none: "No fault found. That does not prove that there is none.",
  gap: "Something seems to be missing.",
  error: "Something seems to be wrong.",
  unsure: "The review could not judge this answer.",
};
const KIND = { error: "Error", gap: "Gap", unclear: "Unclear" };
const Words = ({ text }: { text: string }) => <div dangerouslySetInnerHTML={{ __html: wordsToHtml(text) }} />;

/** What the model said about an answer. Everything in it is set as words and formulas, never as HTML. */
export function Review({ review, now }: { review: Told; /** The answer as it stands now. */ now: string }) {
  const [disputed, setDisputed] = useState(review.disputed);
  return (
    <section className="review" aria-label="Review">
      <p className="review__says">
        {SAYS[review.outcome]}
        {review.source !== now && " You have changed your answer since."}
      </p>
      {review.remarks.map((r, i) => (
        <div key={i} className="review__remark">
          <p className="review__kind">{KIND[r.kind]}</p>
          {r.quote && (
            <blockquote>
              <Words text={r.quote} />
            </blockquote>
          )}
          <Words text={r.text} />
        </div>
      ))}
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
    </section>
  );
}
