"use client";

import { usePathname } from "next/navigation";
import { useEffect, useState } from "react";
import { checkedText, inWords, isRead } from "../../lib/handwriting/lines";
import { readHand } from "../../lib/study/handwriting";
import { askReview, lastReview, type Refusal, type Review as Told } from "../../lib/study/review";
import { reader, usePaper, type Ask, type Hand } from "../../lib/study/store";
import { InkRead } from "./InkRead";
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
export function Answer({ id, title, size = "proof", signs, question, name = "solution", unfolded = false }: { id: string; title: string; size?: Size; signs?: string[]; /** The question in words, only where it is made on the spot and cannot be found by its id. */ question?: string; name?: string; /** Whether the field is in sight from the start. */ unfolded?: boolean }) {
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
  // eslint-disable-next-line react-hooks/exhaustive-deps
  useEffect(() => void (unfolded && paper && look()), [unfolded, !paper]);
  const words = inWords(answer);
  const kept = `Your ${name} is kept.`;
  // What is typed can be reviewed without it, so handwriting never stands in the way.
  const unread = !!answer.hand?.strokes.length && !isRead(answer.hand);
  const unchecked = !!answer.hand?.strokes.length && !checkedText(answer.hand);
  const read = async (hand: Hand) => {
    setAsked(true);
    setTold("Your handwriting is being read. It can take half a minute.");
    try {
      const r = await readHand(hand);
      // Written on in the meantime: what was read keeps its strokes, and the paper keeps the rest.
      if ("read" in r) change((p) => (p.answer?.hand ? { ...p, answer: { ...p.answer, hand: { ...p.answer.hand, read: r.read } } } : p));
      setTold("read" in r ? "" : `${r.why === "limit" ? "Your handwriting has been read as often as one day allows. Try again tomorrow, or type." : r.why === "failed" ? "It could not be read this time. Try again later, or type." : r.why === "too-long" ? "This is too much to read at once." : WHY[r.why]} ${kept}`);
    } catch {
      setTold(`It could not be read this time. ${kept}`);
    }
    setAsked(false);
  };
  const send = async () => {
    if (!words.trim()) return setTold(`First have your handwriting read, and say whether it was read rightly. ${kept}`);
    setAsked(true);
    setTold(`${unchecked ? "Only what you typed is being reviewed, since your handwriting has not been checked." : "The review is being written."} It can take a minute or two.`);
    try {
      const r = await askReview(id, words);
      if ("review" in r) setReview(r.review);
      setTold("review" in r ? "" : `${WHY[r.why]} ${kept}`);
    } catch {
      setTold(`${WHY.unread} ${kept}`);
    }
    setAsked(false);
  };
  return (
    <details className="answer" open={unfolded || undefined} onToggle={(e) => e.currentTarget.open && look()}>
      <summary>{some ? `Your ${name}` : `Write your ${name}`}</summary>
      {paper && (
        <div data-study="">
          <MathField value={answer} size={size} signs={signs} onChange={(a) => (asked || setTold(""), change((p) => ({ ...p, title, answer: a, ask })))} />
          {answer.hand && <InkRead hand={answer.hand} onChange={(hand) => change((p) => (p.answer ? { ...p, answer: { ...p.answer, hand } } : p))} />}
          <p className="answer__acts">
            {unread && (
              <button type="button" className="btn" disabled={asked} onClick={() => void read(answer.hand!)}>
                Read my handwriting
              </button>
            )}
            <button type="button" className="btn" disabled={!some || asked} onClick={() => void send()}>
              Ask for a review
            </button>
            <span role="status">{told || (some ? "Kept as you write." : "")}</span>
          </p>
          {open && <p className="answer__note">For a review, your words are sent to Anthropic, whose model reads them. To have your handwriting read, a picture of it is sent there too. Your name is not sent.</p>}
          {review && <Review key={review.id} review={review} now={words} answer={answer} />}
        </div>
      )}
    </details>
  );
}
