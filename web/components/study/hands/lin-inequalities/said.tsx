import { Fragment } from "react";
import { signed } from "../kit";
import type { Row } from "./rows";

/** A sum of multiples of the unknowns, as one writes it. */
export function Sum({ a, name = "x" }: { a: number[]; name?: string }) {
  const terms = a.map((v, j) => ({ v, j })).filter((t) => t.v !== 0);
  if (!terms.length) return <>0</>;
  return (
    <>
      {terms.map(({ v, j }, i) => (
        <Fragment key={j}>
          {i ? (v < 0 ? " − " : " + ") : v < 0 ? "−" : ""}
          {Math.abs(v) !== 1 && Math.abs(v)}
          <i>{name}</i>
          <sub>{j + 1}</sub>
        </Fragment>
      ))}
    </>
  );
}
export const Line = ({ r }: { r: Row }) => (
  <>
    <Sum a={r.a} /> ≤ {signed(r.b)}
  </>
);
