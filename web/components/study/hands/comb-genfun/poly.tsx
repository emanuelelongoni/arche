import { Fragment } from "react";

/** A polynomial in a sentence, from the list of its coefficients. */
export function Poly({ p }: { p: number[] }) {
  const terms = p.map((c, n) => ({ c, n })).filter((t) => t.c);
  if (!terms.length) return <>0</>;
  return (
    <>
      {terms.map(({ c, n }, i) => (
        <Fragment key={n}>
          {i ? (c < 0 ? " − " : " + ") : c < 0 ? "−" : ""}
          <span style={{ whiteSpace: "nowrap" }}>
            {Math.abs(c) === 1 && n ? "" : Math.abs(c)}
            {n > 0 && "X"}
            {n > 1 && <sup style={{ fontSize: "0.7em", lineHeight: 0 }}>{n}</sup>}
          </span>
        </Fragment>
      ))}
    </>
  );
}
