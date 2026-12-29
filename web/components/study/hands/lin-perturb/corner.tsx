"use client";

import { Scrub, kept } from "../kit";
import { dec } from "../numbers";
import "./sums.css";

const own = kept({ n: 16, e: 16 });
const n1 = (x: number) => +x.toFixed(1);

/** One tiny entry in the corner of the shift, and where the eigenvalues go. */
export default function Corner() {
  const { n, e } = own.use();
  const r = 10 ** (-e / n);
  const ten = (k: number) => (
    <>
      10<sup>−{k}</sup>
    </>
  );
  const R = 130;
  const factor = e - e / n;
  return (
    <div className="push">
      <p>
        The matrix has <Scrub value={n} min={2} max={30} px={12} label="Number of rows" on={(v) => own.set({ n: v })} /> rows, and the entry in the corner is 10<sup>−</sup>
        <Scrub value={e} min={1} max={16} px={14} label="Number of decimals" on={(v) => own.set({ e: v })} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 340 300" className="art art--square" role="img" aria-label={`${n} eigenvalues on a circle with the radius ${dec(r, 3)}, inside the unit circle`}>
          <path className="axis" d="M20 150H320M170 10V290" />
          <circle className="push__orbit" cx={170} cy={150} r={R} />
          <circle className="push__faint" cx={170} cy={150} r={n1(r * R)} />
          {Array.from({ length: n }, (_, k) => {
            const t = (2 * Math.PI * k) / n;
            return <circle key={k} className="dot-b" cx={n1(170 + r * R * Math.cos(t))} cy={n1(150 - r * R * Math.sin(t))} r={n1(Math.min(4.5, Math.max(1.6, (r * R * Math.PI) / n)))} />;
          })}
          <circle className="dot-a" cx={170} cy={150} r={4.5} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            {e % n === 0 ? "" : "About "}
            {e % n === 0 ? (e / n === 1 ? "0.1" : ten(e / n)) : dec(r, r < 0.1 ? 4 : 3)}
          </p>
          <p>
            All {n} eigenvalues were 0. After a push of {ten(e)} each of them has this size, {factor < 3 ? `${factor % 1 ? "about " : ""}${Math.round(10 ** factor * 10) / 10} times the push` : <>{factor % 1 ? "more than " : ""}10<sup>{Math.floor(factor)}</sup> times the push</>}.
          </p>
          <p>In a symmetric matrix with the same push at two mirrored places, no eigenvalue could move by more than {ten(e)}.</p>
        </div>
      </div>
    </div>
  );
}
