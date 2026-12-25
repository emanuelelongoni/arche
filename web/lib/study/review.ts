// The review of an answer by a model: what the browser sends and what it is told. The question, a good
// answer and what an answer must have are found on the server by the id (lib/review/exercise.ts).

export interface Remark {
  /** A slip of the pen is mended in passing and never counts against the answer. */
  kind: "error" | "gap" | "unclear" | "slip";
  /** The passage it is about, exactly as in the answer; empty when something is missing altogether. */
  quote: string;
  /** Words with LaTeX between dollar signs; empty for a slip. */
  text: string;
  /** For a slip only: the passage as it should be. */
  fix?: string;
}
/** Never "correct": that no fault was found does not mean that there is none. */
export type Outcome = "none" | "gap" | "error" | "unsure";

export interface Review {
  id: string;
  /** The answer as it was when it was read. */
  source: string;
  remarks: Remark[];
  outcome: Outcome;
  /** Whether the reader said that the review is wrong. */
  disputed: boolean;
}
/** Why there is no review. */
export type Refusal = "not-connected" | "signin" | "not-open" | "unread" | "too-long" | "no-exercise" | "limit" | "failed";
export type ReviewReply = { review: Review } | { why: Refusal };

export async function askReview(id: string, source: string): Promise<ReviewReply> {
  const r = await fetch("/api/review", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ id, source }) });
  return (await r.json()) as ReviewReply;
}
/** Whether this reader may ask for reviews, and the last one of this exercise. */
export async function lastReview(id: string): Promise<{ open: boolean; review: Review | null }> {
  const r = await fetch(`/api/review?exercise=${encodeURIComponent(id)}`);
  return r.ok ? ((await r.json()) as { open: boolean; review: Review | null }) : { open: false, review: null };
}
export const dispute = async (review: string) => (await fetch(`/api/review?review=${review}`, { method: "PATCH" })).ok;
