// What will be asked of the AI that reads a solution, and what it will answer. The page is written
// against these; the route that answers is not connected in the prototype.
import type { Ask, Written } from "./store";

export interface ReviewRequest extends Ask {
  /**
   * The question, by its id. The route finds the statement, a model answer, what a good answer has
   * and the usual mistakes in the library by it; none of that is taken from the browser.
   */
  id: string;
  /** As typed. Mathematics may be LaTeX or symbols. */
  source: string;
  /** Handwriting, as strokes, to be read before it is judged. */
  hand: Written["hand"];
}
export interface ReviewReply {
  status: "not-connected" | "read" | "reviewed";
  /** For handwriting: what was read, which the reader confirms before anything is judged. */
  reading?: string;
  /** Each remark is about a passage of the solution, quoted, so that it can stand beside it. */
  remarks?: { quote: string; kind: "gap" | "error" | "unclear" | "good"; text: string }[];
  verdict?: "complete" | "incomplete" | "wrong";
}
export async function review(ask: ReviewRequest): Promise<ReviewReply> {
  const r = await fetch("/api/review", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(ask) });
  return (await r.json()) as ReviewReply;
}
