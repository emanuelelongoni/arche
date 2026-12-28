"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { nearest, norm, type Num, type Ring } from "./ring";
import "./grid.css";

/** The reader's ring: n, and whether the middles were added. The quotient is the point u/24 + (v/48)·√−n, or the farthest point. */
const own = kept<{ n: number; fine: boolean; u: number; v: number; far: boolean }>({ n: 3, fine: false, u: 9, v: 20, far: false });
const [W, H, S] = [560, 420, 100];
const [CX, CY] = [230, 300];

/** The numbers of the grid with a norm of at most 3. */
function small(r: Ring) {
  const out: Num[] = [];
  for (let y = -4; y <= 4; y++) for (let x = -6; x <= 6; x++) if (norm(r, [x, y]) <= 3) out.push([x, y]);
  return out;
}

function Divide({ n, fine, ring, d2 }: { n: number; fine: boolean; ring: boolean; d2: number }) {
  const d = dec(Math.sqrt(d2));
  const edge = Math.abs(d2 - 1) < 1e-9;
  return (
    <>
      <p className="big">{edge ? "Exactly on the edge: the distance is 1." : d2 < 1 ? `Distance ${d}: here one can divide.` : `A hole. The distance is ${d}.`}</p>
      <p>{edge ? "The remainder is as large as the divisor, and not smaller." : d2 < 1 ? `The remainder has ${d} times the absolute value of the divisor.` : "Whatever number of the grid you take, the remainder is larger than the divisor."}</p>
      <p>
        {!ring
          ? `But with the middles these numbers are not a ring. For w² = w − ${n + 1}/4, and ${n + 1} is not divisible by 4. So the picture says nothing about division.`
          : fine
            ? n === 3
              ? "No point is farther from this grid than 1/√3, about 0.58."
              : `The farthest point has the distance ${n + 1}/(4√${n}), about ${dec((n + 1) / (4 * Math.sqrt(n)))}.`
            : `The farthest point is the middle of a rectangle, with the distance ${n === 3 ? "1" : `√${n + 1}/2, about ${dec(Math.sqrt(n + 1) / 2)}`}.`}
      </p>
    </>
  );
}

function Size({ n, fine, ring, few }: { n: number; fine: boolean; ring: boolean; few: number }) {
  if (!ring)
    return (
      <>
        <p className="big">This is not a ring.</p>
        <p>There is nothing to divide in, and no size to look for. Leave the middles out, or take an n with the remainder 3 modulo 4.</p>
      </>
    );
  const units = fine ? (n === 3 ? 6 : 2) : n === 1 ? 4 : 2;
  const more = few - 1 - units;
  const works = fine ? n <= 11 : n <= 2;
  return (
    <>
      <p className="big">{!more ? "No size can work here, however strange." : works ? "Here the absolute value is a good size." : "This one slips through."}</p>
      <p>
        {few} numbers have a norm of at most 3: 0, {units} units, and {more || "no"} {more === 1 ? "other" : "others"}.{" "}
        {!more
          ? "The smallest number that is neither 0 nor a unit would have to be among them. There is none."
          : works
            ? "Those are possible places for the smallest number that is neither 0 nor a unit."
            : "√−3 and −√−3 could be the smallest numbers that are neither 0 nor units. So this argument excludes nothing. What excludes the ring are the two factorisations of 4."}
      </p>
    </>
  );
}

/** The reader's own ring in two parts of the text: a quotient over the discs (`divide`), and the numbers with small norm (`size`). */
export default function OwnRing({ show = "divide" }: { show?: "divide" | "size" }) {
  const { n, fine, u, v, far } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const r: Ring = fine ? { t: 1, k: (n + 1) / 4, sign: "w" } : { t: 0, k: n, sign: "" };
  const ring = !fine || n % 4 === 3;
  const root = Math.sqrt(n);
  // Coordinates of the quotient: x + y√−n.
  const [x, y] = far ? [0.5, fine ? (n - 1) / (4 * n) : 0.5] : [u / 24, v / 48];
  const { q, d2 } = nearest(r, fine ? [x - y, 2 * y] : [x, y]);
  const h = (fine ? 0.5 : 1) * root;
  const size = show === "size";
  const at = ([a, b]: Num) => [(size ? W / 2 : CX) + (a + (r.t * b) / 2) * S, (size ? H / 2 : CY) - b * h * S] as const;
  const [px, py] = [CX + x * S, CY - y * root * S];
  const [nx, ny] = at(q);
  const grid: Num[] = [];
  for (let b = -9; b <= 9; b++)
    for (let a = -12; a <= 12; a++) {
      const [X, Y] = at([a, b]);
      if (X > -S && X < W + S && Y > -S && Y < H + S) grid.push([a, b]);
    }
  const few = small(r);
  const move = (a: number, b: number) => own.set({ far: false, u: clamp(a, -48, 72), v: clamp(b, Math.ceil(-48 / root), Math.floor(134 / root)) });
  return (
    <>
      <p>
        {size ? "This is still your ring. " : ""}Take √−<Scrub value={n} min={1} max={23} label="The number n" on={(m) => own.set({ n: m, v: clamp(v, Math.ceil(-48 / Math.sqrt(m)), Math.floor(134 / Math.sqrt(m))) })} />, and leave the middles of the rectangles out or add them.
      </p>
      <Choose names={["without the middles", "with the middles"]} at={fine ? 1 : 0} on={(i) => own.set({ fine: !!i })} label="Which grid" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={size ? `${few.length} numbers have a norm of at most 3` : `The distance from the quotient to the grid is ${dec(Math.sqrt(d2))}`}>
          <clipPath id={`rq-${show}`}>
            <rect width={W} height={H} rx={14} />
          </clipPath>
          <rect width={W} height={H} rx={14} className="rq-field" />
          <g clipPath={`url(#rq-${show})`}>
            {!size && (
              <g className="rq-disc">
                {grid.map((z) => (
                  <circle key={z.join()} cx={at(z)[0].toFixed(1)} cy={at(z)[1].toFixed(1)} r={S} />
                ))}
              </g>
            )}
            {size && <circle cx={W / 2} cy={H / 2} r={(Math.sqrt(3) * S).toFixed(1)} className="rq-disc" />}
            {grid.map((z) => (
              <circle key={z.join()} cx={at(z)[0].toFixed(1)} cy={at(z)[1].toFixed(1)} r={5} className={size && few.some((w) => w[0] === z[0] && w[1] === z[1]) ? "rq-on" : "rq-stone"} />
            ))}
            {!size && <path className="goal" d={`M${px.toFixed(1)} ${py.toFixed(1)}L${nx.toFixed(1)} ${ny.toFixed(1)}`} />}
          </g>
          <text x={(size ? W / 2 : CX) + 13} y={(size ? H / 2 : CY) + 21}>
            0
          </text>
          {!size && <Grip svg={svg} x={+px.toFixed(1)} y={+py.toFixed(1)} now={Math.round(x * 100)} says={`${dec(x)} + ${dec(y)} times the root`} kind="b" label="The exact quotient" move={(a, b) => move(Math.round(((a - CX) / S) * 24), Math.round(((CY - b) / S / root) * 48))} nudge={(d, up) => move(Math.round(x * 24) + (up ? 0 : d), Math.round(y * 48) + (up ? d : 0))} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": size ? "12em" : "14em" } as React.CSSProperties}>
          {size ? <Size n={n} fine={fine} ring={ring} few={few.length} /> : <Divide n={n} fine={fine} ring={ring} d2={d2} />}
        </div>
      </div>
      {!size && (
        <p className="hands__acts">
          <button type="button" className="drill__link" onClick={() => own.set({ far: true })}>
            Go to the farthest point
          </button>
        </p>
      )}
    </>
  );
}
