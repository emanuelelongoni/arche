import { dec } from "../numbers";

/** A positive number: with decimals while it is small, and as a power of ten if it is large or tiny. */
export function Size({ v }: { v: number }) {
  if (!Number.isFinite(v)) return <>more than any number that the machine knows</>;
  if (v === 0) return <>0</>;
  if (v < 9999 && v >= 0.001) return <>{dec(v, v < 0.1 ? 3 : v < 10 ? 2 : 0)}</>;
  let p = Math.floor(Math.log10(v));
  let m = Math.round(v / 10 ** p);
  if (m === 10) [m, p] = [1, p + 1];
  return (
    <span style={{ whiteSpace: "nowrap" }}>
      {m === 1 ? "" : `${m} · `}10<sup>{p < 0 ? `−${-p}` : p}</sup>
    </span>
  );
}
