import { dec } from "../numbers";
import type { Table } from "./plane";
import "./plane.css";

/** With all its decimals if there are at most four, otherwise rounded to two. */
export const plain = (v: number) => dec(v, [0, 1, 2, 3, 4].find((n) => Math.abs(v * 10 ** n - Math.round(v * 10 ** n)) < 1e-9) ?? 2);

/** A table of four numbers between brackets. */
export function Entries({ t, name }: { t: Table; name?: string }) {
  return (
    <span className="tab4" role="img" aria-label={`${name ? name + ": " : ""}first row ${plain(t[0])}, ${plain(t[1])}; second row ${plain(t[2])}, ${plain(t[3])}`}>
      {t.map((v, i) => (
        <span key={i} className={i % 2 ? "tab4__b" : "tab4__a"}>
          {plain(v)}
        </span>
      ))}
    </span>
  );
}
