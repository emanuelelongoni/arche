import { Fragment } from "react";
import { Scrub } from "../kit";
import "./parts.css";

/** Lengths of chains that the reader pulls. 0 is no chain. */
export const Lengths = ({ of, on }: { of: number[]; on: (l: number[]) => void }) => (
  <>
    {of.map((x, i) => (
      <Fragment key={i}>
        {i > 0 && " "}
        <Scrub value={x} min={0} max={6} px={22} label={`Length of chain ${i + 1}`} on={(n) => on(of.map((y, j) => (j === i ? n : y)))} />
      </Fragment>
    ))}
  </>
);

const [DX, DY] = [58, 40];
/** Dots in rows, each pushed to the next: given by the rows, of which `gone` columns can no longer be reached, or by the columns, where a dot with nothing before it is empty. */
export function Dots({ rows, columns, gone = 0, label, height = 5 }: { rows?: number[]; columns?: number[]; gone?: number; label: string; height?: number }) {
  const is = (i: number, j: number) => (rows ? j < (rows[i] ?? 0) : i < columns![j]);
  const count = rows ? rows.length : Math.max(0, ...columns!);
  const h = Math.max(height, count) * DY + 10;
  const wide = 6 * DX + 30;
  return (
    <svg viewBox={`0 0 ${wide} ${h}`} className="art chains" role="img" aria-label={label}>
      {Array.from({ length: count }, (_, i) =>
        Array.from({ length: 6 }, (_, j) => {
          if (!is(i, j)) return null;
          const [x, y] = [30 + j * DX, 25 + i * DY];
          const lost = columns ? j > 0 && !is(i, j - 1) : j < gone;
          return (
            <Fragment key={`${i}${j}`}>
              {is(i, j + 1) && <path className="chains__step" d={`M${x + 13} ${y}H${x + DX - 14}m-7 -5l7 5l-7 5`} />}
              <circle className={lost ? "chains__lost" : "chains__dot"} cx={x} cy={y} r={8} />
            </Fragment>
          );
        }),
      )}
    </svg>
  );
}
