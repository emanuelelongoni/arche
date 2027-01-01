import { dec } from "../numbers";
import type { Table } from "./plane";
import "./plane.css";

export const plain = (v: number) => (Number.isInteger(v) ? dec(v, 0) : dec(v, Number.isInteger(v * 2) ? 1 : 2));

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
