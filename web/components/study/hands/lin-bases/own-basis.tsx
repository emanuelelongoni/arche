"use client";

import { useRef } from "react";
import { Choose, kept } from "../kit";
import { Combination, Ratio, Table } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip } from "../lin-shared/sheet";
import type { P2 } from "./names";
import { MAPS, diagonal, image, square, tableIn } from "./tables";

/** The map that is looked at, and the reader's own basis. */
const own = kept<{ at: number; b: [P2, P2] }>({ at: 0, b: [[2, 1], [-1, 1]] });
const S = 46;
const cells = (A: ReturnType<typeof square>) => A.map((r) => r.map((v, i) => <Ratio key={i} v={v} />));

const AROUND: P2[] = Array.from({ length: 16 }, (_, i) => [Math.cos((i * Math.PI) / 8), Math.sin((i * Math.PI) / 8)]);
/** The direction from the tip `v` in which a name stands furthest from all arrows, and inside the sheet. Beside equals, the one away from (0, 0). */
function free(v: P2, arrows: P2[], taken: P2[]): P2 {
  const far = 26 / S;
  const good = ([x, y]: P2) => {
    const at: P2 = [v[0] + x * far, v[1] + y * far];
    if (Math.abs(at[0]) * S > 215 || Math.abs(at[1]) * S > 190) return -1;
    const gaps = arrows.map((a) => {
      const l = a[0] ** 2 + a[1] ** 2;
      const t = l ? Math.min(1, Math.max(0, (at[0] * a[0] + at[1] * a[1]) / l)) : 0;
      return Math.hypot(at[0] - t * a[0], at[1] - t * a[1]);
    });
    return Math.min(far, ...gaps, ...taken.map((o) => Math.hypot(at[0] - o[0], at[1] - o[1]))) + ((x * v[0] + y * v[1]) / (Math.hypot(...v) || 1)) * 0.02;
  };
  return AROUND.reduce((best, d) => (good(d) > good(best) ? d : best));
}

/** One map, and its table in a basis of the reader's own (`table`). The same table and its square (`square`). */
export default function OwnBasis({ show = "table" }: { show?: "table" | "square" }) {
  const { at, b } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const { A, twice } = MAPS[at];
  const T = tableIn(A, b);
  const to = b.map((v) => image(A, v));
  const name = (i: number) => (
    <i>
      b<sub>{i + 1}</sub>
    </i>
  );
  return (
    <>
      <p>{show === "table" ? "Now choose a basis of your own: pull the tips of the two arrows. The broken arrows are their images. Or look at another map." : "Your basis is still here. This time look at the square of the table, too."}</p>
      <Choose names={MAPS.map((o) => o.name)} at={at} on={(i) => own.set({ at: i })} label="The map" />
      <div className="duo">
        <Sheet svg={svg} s={S} net={T && b} label={`The basis (${b[0].join(", ")}), (${b[1].join(", ")})`}>
          {at === 0 && <path d={`M${240 - 2.4 * S} ${210 + 4.8 * S}L${240 + 2.4 * S} ${210 - 4.8 * S}`} className="goal" strokeDasharray="7 6" />}
          {to.map((v, i) => (
            <Arrow key={i} v={v} s={S} kind={i ? "b" : "a"} thin />
          ))}
          {b.map((v, i) => (
            <g key={i}>
              <Arrow v={v} s={S} kind={i ? "b" : "a"} />
              <Name v={v} s={S} off={26} side={free(v, at ? [...b, ...to] : [...b, ...to, [2.4, 4.8], [-2.4, -4.8]], [b[1 - i]])}>
                b{"₁₂"[i]}
              </Name>
            </g>
          ))}
          {b.map((v, i) => (
            <Tip key={i} svg={svg} v={v} s={S} kind={i ? "b" : "a"} name={`The basis vector b${i + 1}`} on={(p) => own.set({ b: b.map((o, k) => (k === i ? p : o)) as [P2, P2] })} />
          ))}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {!T ? (
            <>
              <p className="big">This is no basis.</p>
              <p>The two vectors lie on one line. They do not give a name to every vector, so there is no table.</p>
            </>
          ) : show === "table" ? (
            <>
              <p className="lab">The table in your basis</p>
              <p className="big">
                <Table of={cells(T)} />
              </p>
              <p>
                The columns say: {name(0)} goes to <Combination of={[{ c: T[0][0], v: name(0) }, { c: T[1][0], v: name(1) }]} />, and {name(1)} goes to <Combination of={[{ c: T[0][1], v: name(0) }, { c: T[1][1], v: name(1) }]} />.
              </p>
              <p>{diagonal(T) ? "Only zeros off the diagonal: your basis suits this map." : at > 1 ? "Look for a basis with only zeros off the diagonal, as long as you like. For this map you will not find one." : "Can you find a basis with only zeros off the diagonal?"}</p>
            </>
          ) : (
            <>
              <p className="lab">The table in your basis, and its square</p>
              <p style={{ fontSize: "1.08em" }}>
                <Table of={cells(T)} />
                <span style={{ margin: "0 0.5em" }}>·</span>
                <Table of={cells(T)} />
                <span style={{ margin: "0 0.5em" }}>=</span>
                <Table of={cells(square(T))} />
              </p>
              <p>{twice}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
