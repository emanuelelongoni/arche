"use client";

import { usePathname } from "next/navigation";
import { useState } from "react";
import { askReview, lastReview, type Refusal, type Review as Told } from "../../lib/study/review";
import { reader, usePaper, type Ask } from "../../lib/study/store";
import { MathField, type Size } from "./MathField";
import { Review } from "./Review";

const WHY: Record<Refusal, string> = {
  "not-connected": "Reviews are not connected yet.",
  signin: "Reviews are for readers who are signed in.",
  "not-open": "Reviews are being tried out and are not open to everyone yet.",
  unread: "The review could not be asked for.",
  "too-long": "This is too long for a review.",
  "no-exercise": "This question cannot be reviewed yet.",
  limit: "You have had all the reviews of one day. Ask again tomorrow.",
  failed: "There is no review this time. Try again later.",
};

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
  // Whether this reader has reviews, and the last one, is asked for when the place is opened.
  const [open, setOpen] = useState(false);
  const [review, setReview] = useState<Told | null>(null);
  const look = () => {
    if (reader && !open) void lastReview(id).then((r) => (setOpen(r.open), setReview((now) => now ?? r.review)), () => {});
  };
  const send = async () => {
    const kept = `Your ${name} is kept.`;
    if (!answer.source.trim()) return setTold(`Only typed answers can be reviewed yet. ${kept}`);
    setAsked(true);
    setTold("The review is being written. It can take a minute or two.");
    try {
      const r = await askReview(id, answer.source);
      if ("review" in r) setReview(r.review);
      setTold("review" in r ? "" : `${WHY[r.why]} ${kept}`);
    } catch {
      setTold(`${WHY.unread} ${kept}`);
    }
    setAsked(false);
  };
  return (
    <details className="answer" onToggle={(e) => e.currentTarget.open && look()}>
      <summary>{some ? `Your ${name}` : `Write your ${name}`}</summary>
      {paper && (
        <div data-study="">
          <MathField value={answer} size={size} signs={signs} onChange={(a) => (asked || setTold(""), change((p) => ({ ...p, title, answer: a, ask })))} />
          <p className="answer__acts">
            <button type="button" className="btn" disabled={!some || asked} onClick={() => void send()}>
              Ask for a review
            </button>
            <span role="status">{told || (some ? "Kept as you write." : "")}</span>
          </p>
          {open && <p className="answer__note">What you typed is sent to Anthropic, whose model reads it, without your name. Handwriting is not sent.</p>}
          {review && <Review key={review.id} review={review} now={answer.source} />}
        </div>
      )}
    </details>
  );
}
