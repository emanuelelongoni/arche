import { inside, say, type Num, type Ring } from "./ring";

/** Euclid's algorithm, written out: a = q · b + rest. */
export function Lines({ r, lines }: { r: Ring; lines: { a: Num; b: Num; q: Num; rest: Num }[] }) {
  return (
    <p className="rq-lines">
      {lines.map(({ a, b, q, rest }, i) => (
        <span key={i}>
          {say(r, a)} = {inside(r, q)} · {inside(r, b)}
          {rest[0] || rest[1] ? ` + ${inside(r, rest)}` : ""}
        </span>
      ))}
    </p>
  );
}
