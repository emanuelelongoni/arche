import { Fragment, type ReactNode } from "react";
import { Scrub, signed } from "../kit";
import type { Q } from "./exact";
import "./parts.css";

/** A rational number, as it is written in a sentence. */
export function Ratio({ v: [n, d] }: { v: Q }) {
  return (
    <span className="quot">
      {n < 0 && "−"}
      {d === 1 ? (
        Math.abs(n)
      ) : (
        <>
          <sup>{Math.abs(n)}</sup>⁄<sub>{d}</sub>
        </>
      )}
    </span>
  );
}

/** A table of numbers between two lines, row by row. */
export function Table({ of }: { of: ReactNode[][] }) {
  return (
    <span className="tab" style={{ "--cols": of[0].length } as React.CSSProperties}>
      {of.flat().map((x, i) => (
        <span key={i}>{x}</span>
      ))}
    </span>
  );
}

/** The same with whole numbers that the reader pulls. `name` says of an entry what it is called. */
export function OwnTable({ of, on, min = -9, max = 9, name = (i, j) => `Row ${i + 1}, column ${j + 1}`, lit }: { of: number[][]; on: (rows: number[][]) => void; min?: number; max?: number; name?: (i: number, j: number) => string; lit?: (i: number, j: number) => boolean }) {
  return (
    <span className="tab tab--own" style={{ "--cols": of[0].length } as React.CSSProperties}>
      {of.map((r, i) =>
        r.map((v, j) => (
          <span key={`${i}${j}`} data-lit={lit?.(i, j) || undefined}>
            <Scrub value={v} min={min} max={max} px={18} label={name(i, j)} on={(to) => on(of.map((s, k) => (k === i ? s.map((o, l) => (l === j ? to : o)) : s)))} />
          </span>
        )),
      )}
    </span>
  );
}

/** A combination such as 2a − ½b. What has the coefficient 0 is left out, and with nothing left it is 0. A term without `v` is a number alone. */
export function Combination({ of }: { of: { c: Q; v?: ReactNode }[] }) {
  const some = of.filter(({ c }) => c[0]);
  return (
    <span className="said-sum">
      {some.length
        ? some.map(({ c, v }, i) => (
            <Fragment key={i}>
              {i ? (c[0] < 0 ? " − " : " + ") : c[0] < 0 && "−"}
              {(!v || Math.abs(c[0]) !== 1 || c[1] !== 1) && (
                <>
                  <Ratio v={[Math.abs(c[0]), c[1]]} />
                  {v && <>&thinsp;</>}
                </>
              )}
              {v}
            </Fragment>
          ))
        : "0"}
    </span>
  );
}

/** A vector by its coordinates, which stay on one line. */
export const Triple = ({ v }: { v: number[] }) => <span className="triple">({v.map(signed).join(", ")})</span>;

/** A rational vector on one line. */
export const Vector = ({ v }: { v: Q[] }) => (
  <span className="triple">
    (
    {v.map((x, i) => (
      <Fragment key={i}>
        {i > 0 && ", "}
        <Ratio v={x} />
      </Fragment>
    ))}
    )
  </span>
);

/** a, b and c. */
export const and = (o: ReactNode[]) =>
  o.map((x, i) => (
    <Fragment key={i}>
      {i > 0 && (i === o.length - 1 ? " and " : ", ")}
      {x}
    </Fragment>
  ));
/** Whole numbers with a true minus sign, and with a gap in large ones. */
export const whole = (n: number) => (n < 0 ? "−" : "") + Math.abs(n).toString().replace(/\B(?=(\d{3})+$)/g, "\u202f");
