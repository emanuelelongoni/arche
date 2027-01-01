import type { Perm } from "./perm";
import "./solvable.css";

const TALL = [62, 76, 54, 70, 58];

/** Books on a shelf, from the left to the right. `turned` says which book stands where book i stood at first. */
export function Shelf({ turned, small }: { turned: Perm; small?: boolean }) {
  return (
    <div className={small ? "gs-shelf gs-shelf--small" : "gs-shelf"} role="img" aria-label={`The books stand in the order ${turned.map((b) => b + 1).join(", ")}.`}>
      {turned.map((b, i) => (
        <span key={i} data-off={b !== i || undefined} style={{ height: TALL[b] * (small ? 0.6 : 1.15) }}>
          {b + 1}
        </span>
      ))}
    </div>
  );
}
