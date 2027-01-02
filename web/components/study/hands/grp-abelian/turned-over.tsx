"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Scrub, signed } from "../kit";
import { columnsOf, contains, order, pair, partner, right, rows, type Sub } from "./partner";
import type { Point } from "./plane";
import "./grp-abelian.css";

const Type = ({ of: [a, b] }: { of: Point }) =>
  a * b === 1 ? (
    <>trivial</>
  ) : (
    <span className="ab-unbroken">
      {a > 1 && (
        <>
          <i>C</i>
          <sub>{a}</sub> ×{" "}
        </>
      )}
      <i>C</i>
      <sub>{b}</sub>
    </span>
  );
const Matrix = ({ m, name }: { m: [Point, Point]; name: string }) => (
  <span className="ab-small" role="img" aria-label={`${name}: rows ${m.map((r) => r.map(signed).join(", ")).join("; ")}`}>
    {m.flat().map((v, i) => (
      <span key={i}>{signed(v)}</span>
    ))}
  </span>
);

/** The subgroups of a product of two cyclic groups. A tap on one shows its partner on the other side. */
export default function TurnedOver() {
  const [{ m, n }, group] = useState({ m: 4, n: 4 });
  const [at, choose] = useState<string | null>("2,1,0");
  const { list, places, lines, key } = useMemo(() => {
    const { rows: r, key } = rows(m, n);
    const step = r.length > 1 ? 330 / (r.length - 1) : 0;
    const places = new Map<string, Point>();
    r.forEach((row, l) => row.forEach((h, i) => places.set(key(h), [300 + (i - (row.length - 1) / 2) * Math.min(76, 560 / Math.max(1, row.length)), 370 - l * step])));
    const lines = r.flatMap((row, l) => row.flatMap((h) => (r[l + 1] ?? []).filter((g) => contains(g, h)).map((g) => [h, g] as [Sub, Sub])));
    return { list: r.flat(), places, lines, key };
  }, [m, n]);
  const h = list.find((x) => key(x) === at) ?? list[0];
  const o = partner(m, n, h);
  const [A, B] = [columnsOf(h), right(m, n, h)];
  const put = (x: number, y: number) => {
    group({ m: x, n: y });
    choose(null);
  };
  const [hx, hy] = places.get(key(h))!;
  const [ox, oy] = places.get(key(o))!;
  const self = key(o) === key(h);
  return (
    <>
      <p>
        The subgroups of{" "}
        <span className="ab-unbroken">
          <i>C</i>
          <sub>
            <Scrub value={m} min={1} max={9} px={26} label="Elements of the first factor" on={(x) => put(x, n)} />
          </sub>{" "}
          × <i>C</i>
          <sub>
            <Scrub value={n} min={1} max={9} px={26} label="Elements of the second factor" on={(y) => put(m, y)} />
          </sub>
        </span>
        , the larger ones higher up. Tap one.
      </p>
      <div className="duo">
        <svg viewBox="0 0 600 400" className="art" role="group" aria-label={`${list.length} subgroups`}>
          {lines.map(([a, b]) => {
            const lit = [key(a), key(b)].includes(key(h)) || [key(a), key(b)].includes(key(o));
            return <path key={`${key(a)} ${key(b)}`} d={`M${places.get(key(a))!.join(" ")}L${places.get(key(b))!.join(" ")}`} className={lit ? "goal" : "ab-line"} />;
          })}
          {list.map((x) => {
            const [u, v] = places.get(key(x))!;
            const say = `Subgroup with ${order(m, n, x)} ${order(m, n, x) === 1 ? "element" : "elements"}, matrix ${columnsOf(x).map((c) => c.join(" ")).join(", ")}`;
            return (
              <g
                key={key(x)}
                transform={`translate(${u} ${v})`}
                className="ab-node"
                role="button"
                tabIndex={0}
                aria-label={say}
                aria-pressed={key(x) === key(h)}
                onClick={() => choose(key(x))}
                onKeyDown={(e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  choose(key(x));
                }}
              >
                <circle r={18} className="hit" />
                <circle r={8} className="ab-knot" />
              </g>
            );
          })}
          <g className="ab-over">
            <circle cx={ox} cy={oy} r={self ? 17 : 12} className={self ? "ab-ring" : "dot-b"} />
            <circle cx={hx} cy={hy} r={12} className="dot-a" />
          </g>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
          <p className="big">{self ? "H is its own partner." : "H and its partner"}</p>
          <p>
            <i>H</i> is <Type of={pair(B)} />, and the quotient by it is <Type of={pair(A)} />.
          </p>
          <p>
            The partner is <Type of={pair(right(m, n, o))} />, and the quotient by it is <Type of={pair(columnsOf(o))} />.
          </p>
          <p className="ab-product">
            <Matrix m={[[m, 0], [0, n]]} name="C" /> = <Matrix m={[[A[0][0], A[1][0]], [A[0][1], A[1][1]]]} name="A" /> · <Matrix m={B} name="B" />
          </p>
          <p className="ab-product">
            <Matrix m={[[m, 0], [0, n]]} name="C" /> = <Matrix m={[[B[0][0], B[1][0]], [B[0][1], B[1][1]]]} name="B transposed" /> · <Matrix m={[[A[0][0], A[0][1]], [A[1][0], A[1][1]]]} name="A transposed" />
          </p>
        </div>
      </div>
    </>
  );
}
