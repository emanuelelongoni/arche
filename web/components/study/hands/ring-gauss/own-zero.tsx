"use client";

import { useRef, type KeyboardEvent } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp } from "../numbers";
import { GAUSS, mod, say, type Num } from "../ring-quadratic/ring";
import { basis, quotient, rest } from "./classes";
import "../ring-quadratic/grid.css";

const GIVEN: { z: Num; name: string }[] = [
  { z: [2, 1], name: "2 + i" },
  { z: [3, 2], name: "3 + 2i" },
  { z: [2, 2], name: "2 + 2i" },
  { z: [3, 0], name: "3" },
  { z: [1, 0], name: "1" },
];
/** What the reader sets to zero, and the squares of their tile. */
const own = kept<{ z: Num; tile: Num[] }>({ z: [3, 1], tile: [[0, 0], [1, 0], [0, 1], [-1, 0], [0, -1]] });
const [X, Y, D] = [5, 4, 44];
const [W, H] = [(2 * X + 1) * D, (2 * Y + 1) * D];
const SQUARES = Array.from({ length: (2 * X + 1) * (2 * Y + 1) }, (_, i): Num => [(i % (2 * X + 1)) - X, Y - Math.floor(i / (2 * X + 1))]);
const at = ([x, y]: Num) => [(x + X) * D, (Y - y) * D];
const same = (a: Num, b: Num) => a[0] === b[0] && a[1] === b[1];

function Number({ z }: { z: Num }) {
  const { N, n, s, d } = basis(z);
  const name = say(GAUSS, z);
  if (!N)
    return (
      <>
        <p className="big">Nothing happens.</p>
        <p>0 was zero already. All numbers stay different, and no two squares have the same name.</p>
      </>
    );
  if (N === 1)
    return (
      <>
        <p className="big">Everything becomes 0.</p>
        <p>{name === "1" ? "1 is a unit" : `${name} is a unit`}, and every number is a multiple of it.</p>
      </>
    );
  if (d === 1) {
    const c = mod(-s, n);
    return (
      <>
        <p className="big">
          i has become {c}, modulo {n}.
        </p>
        <p>
          Test it: {c}² + 1 = {c * c + 1} = {(c * c + 1) / n} · {n}. One step to the right adds 1, and one step up adds {c}.
        </p>
      </>
    );
  }
  return (
    <>
      <p className="big">i stays a new number.</p>
      <p>
        {z[0] && z[1] ? `Both parts of ${name}` : `${name} and 0, the two parts,`} are divisible by {d}. A multiple of it has this property too, and i − c never has it. So no ordinary number c is equal to i.
      </p>
    </>
  );
}

/** The reader sets z to zero. `number`: what each square becomes. `tile`: a tile with one square of each class. */
export default function OwnZero({ show = "number" }: { show?: "number" | "tile" }) {
  const { z, tile } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const put = (x: number, y: number) => own.set({ z: [clamp(x, -X, X), clamp(y, -Y, Y)] });
  const { N } = basis(z);
  const name = (w: Num) => say(GAUSS, rest(z, w));
  const cls = tile.map((w) => rest(z, w).join());
  const twice = tile.filter((_, i) => cls.indexOf(cls[i]) !== cls.lastIndexOf(cls[i]));
  const good = N > 0 && !twice.length && tile.length === N;
  /** Which copy of the tile lies on this square. */
  const copy = (w: Num) => {
    const i = cls.indexOf(rest(z, w).join());
    return i < 0 ? null : quotient(z, [w[0] - tile[i][0], w[1] - tile[i][1]]);
  };
  const press = (w: Num) => own.set({ tile: tile.some((t) => same(t, w)) ? tile.filter((t) => !same(t, w)) : [...tile, w] });
  const kind = (w: Num) => {
    if (show === "number") return quotient(z, w) || same(w, [0, 0]) ? "rq-cell--zero" : "";
    if (tile.some((t) => same(t, w))) return twice.some((t) => same(t, w)) ? "rq-cell--twice" : "rq-cell--in";
    const q = N && !twice.length ? copy(w) : null;
    return q ? (mod(q[0] + q[1], 2) ? "rq-cell--odd" : "rq-cell--copy") : "";
  };
  return (
    <>
      <p>{show === "number" ? "Pull the ring to the number that shall be zero. Each square shows what has become of its number." : "Build a tile: press squares to add them or to take them away. It fits if it has one square of each class."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.z, z))} on={(i) => own.set({ z: GIVEN[i].z })} label="Set to zero" />
      <div className="duo">
        <svg ref={svg} viewBox={`-2 -2 ${W + 4} ${H + 4}`} className="art art--square" role={show === "number" ? "img" : "group"} aria-label={show === "number" ? `The board, with ${say(GAUSS, z)} set to zero` : `Squares for a tile modulo ${say(GAUSS, z)}`}>
          {SQUARES.map((w) => {
            const [x, y] = at(w);
            const pressed = tile.some((t) => same(t, w));
            return (
              <g key={w.join()}>
                <rect
                  x={x}
                  y={y}
                  width={D}
                  height={D}
                  rx={5}
                  className={`rq-cell ${kind(w)}${show === "tile" ? " rq-press" : ""}`}
                  {...(show === "tile" && {
                    role: "button",
                    tabIndex: Math.abs(w[0]) <= 3 && Math.abs(w[1]) <= 3 ? 0 : -1,
                    "aria-pressed": pressed,
                    "aria-label": `Square ${say(GAUSS, w)}, class ${name(w)}`,
                    onClick: () => press(w),
                    onKeyDown: (e: KeyboardEvent) => {
                      if (e.key !== "Enter" && e.key !== " ") return;
                      e.preventDefault();
                      press(w);
                    },
                  })}
                />
                <text x={x + D / 2} y={y + D / 2 + 6} className={`${name(w).length > 3 ? "rq-s" : "rq-n"}${kind(w) === "rq-cell--zero" ? " rq-n--on" : ""}`}>
                  {name(w).replaceAll(" ", "")}
                </text>
              </g>
            );
          })}
          <rect x={at([0, 0])[0]} y={at([0, 0])[1]} width={D} height={D} rx={5} className="goal" />
          {show === "number" && (
            <g className="rq-hold">
              <circle cx={at(z)[0] + D / 2} cy={at(z)[1] + D / 2} r={19} className="rq-far" />
              <Grip svg={svg} x={at(z)[0] + D / 2} y={at(z)[1] + D / 2} now={z[0]} says={say(GAUSS, z)} kind="a" label="The number that is set to zero" move={(x, y) => put(Math.floor(x / D) - X, Y - Math.floor(y / D))} nudge={(d, up) => put(z[0] + (up ? 0 : d), z[1] + (up ? d : 0))} />
            </g>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "number" ? "11em" : "13em" } as React.CSSProperties}>
          <p className="lab">
            set to zero: <i>z</i> = {say(GAUSS, z)}
          </p>
          {show === "number" ? (
            <Number z={z} />
          ) : !N ? (
            <>
              <p className="big">No tile fits.</p>
              <p>Modulo 0 every number is a class of its own. There are infinitely many, and each would need a square.</p>
            </>
          ) : (
            <>
              <p className="big">{good ? "Your tile fits." : twice.length ? "Two of your squares are equal." : `${N - tile.length} ${N - tile.length === 1 ? "class is" : "classes are"} still missing.`}</p>
              <p>
                {good
                  ? `It has ${N === 1 ? "one square" : `${N} squares, one for each class`}. Its copies, moved by the multiples of ${say(GAUSS, z)}, cover the board without overlap, however strange its shape is.`
                  : twice.length
                    ? `The orange squares have the same number as another one. A copy of the tile would lie on them a second time. The norm is ${N}, and you have ${tile.length} squares.`
                    : `The norm is ${N}, and you have ${tile.length} ${tile.length === 1 ? "square" : "squares"}. The copies do not overlap, but the white squares stay free.`}
              </p>
            </>
          )}
        </div>
      </div>
      {show === "tile" && (
        <p className="hands__acts">
          <button type="button" className="drill__link" onClick={() => own.set({ tile: [[0, 0]] })}>
            Begin again with one square
          </button>
          <button type="button" className="drill__link" onClick={() => own.set({ z: [3, 2], tile: SQUARES.filter(([x, y]) => Math.abs(x) + Math.abs(y) <= 2) })}>
            The diamond for 3 + 2i
          </button>
        </p>
      )}
    </>
  );
}
