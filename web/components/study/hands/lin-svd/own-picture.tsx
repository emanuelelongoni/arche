"use client";

import { useRef } from "react";
import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { keep, terms } from "./table";
import "./own-picture.css";

const N = 10;
const from = (f: (i: number, j: number) => boolean) => Array.from({ length: N * N }, (_, k) => (f(Math.floor(k / N), k % N) ? 1 : 0)).join("");
const GIVEN = [
  { name: "a heart", of: ["0000000000", "0011001100", "0111111110", "0111111110", "0111111110", "0011111100", "0001111000", "0000110000", "0000000000", "0000000000"].join("") },
  { name: "a cross", of: from((i, j) => (i > 3 && i < 6 && j > 0 && j < 9) || (j > 3 && j < 6 && i > 0 && i < 9)) },
  { name: "a chessboard", of: from((i, j) => (i + j) % 2 === 0) },
  { name: "a diagonal", of: from((i, j) => i === j) },
];
/** The reader's own picture, as a line of zeros and ones, and the number of terms that are kept. */
const own = kept({ of: GIVEN[0].of, k: 2 });

/** A number to `d` places. A positive one that would be rounded to zero is called "less than 0.01" instead. */
const about = (x: number, d = 2, less = "less than ") => (x > 0 && x < 0.5 / 10 ** d ? `${less}${1 / 10 ** d}` : dec(x, d));
/** A singular value: one that is zero is calculated as something like 1e-16. */
const value = (s: number, d = 2, less?: string) => about(s > 1e-7 ? s : 0, d, less);

/** A picture that the reader paints, and the sum of its first terms. */
export default function OwnPicture() {
  const { of, k } = own.use();
  const paint = useRef<string | null>(null);
  const A = Array.from({ length: N }, (_, i) => Array.from({ length: N }, (_, j) => +of[i * N + j]));
  const t = terms(A);
  const rank = t.filter((x) => x.s > 1e-7).length;
  const most = Math.min(k, N);
  const B = keep(t, most);
  const next = most < N ? t[most].s : 0;
  const tie = most > 0 && most < N && t[most - 1].s - next < 1e-7 && next > 1e-7;
  const set = (i: number, to: string) => of[i] !== to && own.set({ of: of.slice(0, i) + to + of.slice(i + 1) });
  const cell = (e: { clientX: number; clientY: number }) => (document.elementFromPoint(e.clientX, e.clientY) as HTMLElement | null)?.closest<HTMLElement>("[data-cell]")?.dataset.cell;
  // A value below 0 or above 1 is shown as white or black.
  const grey = (x: number) => ({ background: `color-mix(in srgb, var(--ink) ${Math.round(Math.max(0, Math.min(1, x)) * 100)}%, #fff)` });
  const errors = A.flatMap((r, i) => r.map((x, j) => (x - B[i][j]) ** 2)).reduce((x, y) => x + y, 0);
  return (
    <>
      <p>
        Paint on the left. On the right stand the first <Scrub value={k} min={0} max={N} px={18} label="Number of terms" on={(k) => own.set({ k })} /> terms of your picture. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.of === of)} on={(i) => own.set({ of: GIVEN[i].of })} label="A picture to begin with" />
      <div className="duo duo--even pics">
        <div
          className="pic pic--own"
          onPointerDown={(e) => {
            const i = cell(e);
            if (i === undefined) return;
            e.currentTarget.setPointerCapture(e.pointerId);
            paint.current = of[+i] === "1" ? "0" : "1";
            set(+i, paint.current);
          }}
          onPointerMove={(e) => {
            const i = paint.current !== null ? cell(e) : undefined;
            if (i !== undefined) set(+i, paint.current!);
          }}
          onPointerUp={() => (paint.current = null)}
          onPointerCancel={() => (paint.current = null)}
        >
          {of.split("").map((x, i) => (
            <button
              key={i}
              type="button"
              data-cell={i}
              tabIndex={i === 0 ? 0 : -1}
              aria-pressed={x === "1"}
              aria-label={`Row ${Math.floor(i / N) + 1}, column ${(i % N) + 1}`}
              onClick={(e) => e.detail === 0 && set(i, x === "1" ? "0" : "1")}
              onKeyDown={(e) => {
                const step = { ArrowRight: 1, ArrowLeft: -1, ArrowDown: N, ArrowUp: -N }[e.key];
                if (!step) return;
                e.preventDefault();
                const to = i + step;
                if (to >= 0 && to < N * N && (Math.abs(step) === N || Math.floor(to / N) === Math.floor(i / N))) (e.currentTarget.parentElement!.children[to] as HTMLElement).focus();
              }}
            />
          ))}
        </div>
        <div className="pic" role="img" aria-label={`The first ${most} terms added up`}>
          {B.flat().map((x, i) => (
            <span key={i} style={grey(x)} />
          ))}
        </div>
      </div>
      <div className="svals" role="img" aria-label={`Singular values ${t.map((x) => value(x.s)).join(", ")}`}>
        {t.map((x, i) => (
          <span key={i} data-kept={i < most || undefined} data-next={i === most || undefined}>
            <i style={{ height: `${((x.s / (t[0].s || 1)) * 70).toFixed(1)}px` }} />
            <b>{value(x.s, 1, "<")}</b>
          </span>
        ))}
      </div>
      <div aria-live="polite" className="pics__say">
        <p className="big">{!rank ? "An empty picture is the sum of no terms." : next > 1e-7 ? `The error is ${value(next)}, the first value that is left out.` : `Nothing is missing. This picture has rank ${rank}.`}</p>
        <p>
          {!rank
            ? "Paint something."
            : next > 1e-7
              ? `The squares of the differences of all points add up to ${about(errors)}. ${tie ? "The last value kept and the first one left out are equal, or closer than this calculation can tell. If they are equal, another choice of terms is just as good." : `With ${rank} terms the picture would be complete.`}`
              : most > rank
                ? `${rank} term${rank > 1 ? "s" : ""} would do.`
                : rank === N
                  ? "But ten terms need more numbers than the picture has points."
                  : `${rank} column${rank > 1 ? "s" : ""} and ${rank} row${rank > 1 ? "s" : ""} are enough: ${rank * 2 * N} numbers in place of ${N * N}.`}
        </p>
        {next > 1e-7 && <p>The shades of the sum are rounded, with everything below 0 as white and everything above 1 as black. Both errors are calculated before that.</p>}
      </div>
    </>
  );
}
