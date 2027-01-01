import { Scrub, signed } from "../kit";
import type { Two } from "./count";
import "./matrix.css";

const PLACES = ["top left", "top right", "bottom left", "bottom right"];
/** A matrix with two rows, whose entries can be changed if `on` is given. */
export function Matrix({ of, name, on }: { of: Two; name?: string; on?: (m: Two) => void }) {
  return (
    <span className="matrix">
      {of.map((v, i) =>
        on ? <Scrub key={i} value={v} min={-4} max={4} label={`${name}, ${PLACES[i]}`} on={(to) => on(of.map((w, j) => (j === i ? to : w)) as Two)} /> : <span key={i}>{signed(v)}</span>,
      )}
    </span>
  );
}
