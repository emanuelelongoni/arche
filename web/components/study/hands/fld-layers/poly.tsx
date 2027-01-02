import type { Term } from "./layers";

const Power = ({ of, n }: { of: string; n?: number }) => (n ? <>{of === "X" ? of : <i>{of}</i>}{n > 1 && <sup>{n}</sup>}</> : null);

/** A polynomial. The last coefficient gets a minus sign if it stands alone beside the first, as in X⁶ − t. */
export function Poly({ f, minus = f.length === 2 }: { f: Term[]; minus?: boolean }) {
  return (
    <span className="lay__poly">
      {f.map((c, i) => (
        <span key={i}>
          {i > 0 && (minus ? " − " : " + ")}
          <Power of="s" n={c.s} />
          <Power of="t" n={c.t} />
          <Power of="X" n={c.x} />
        </span>
      ))}
    </span>
  );
}
