// Has the reader's handwriting read by a model.
import { linesFrom, renew, rowsOf, type Said } from "../handwriting/lines";
import { picturesOf } from "../handwriting/page";
import type { Refusal } from "./review";
import type { Hand, Read } from "./store";

export type ReadReply = { lines: Said[] } | { why: Refusal };

export async function readHand(hand: Hand): Promise<{ read: Read } | { why: Refusal }> {
  const rows = rowsOf(hand.strokes);
  const r = await fetch("/api/handwriting", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ pictures: picturesOf(hand, rows), rows: rows.length }) });
  const said = (await r.json()) as ReadReply;
  return "why" in said ? said : { read: renew(hand.read, linesFrom(rows, said.lines)) };
}
