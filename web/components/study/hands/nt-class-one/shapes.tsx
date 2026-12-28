"use client";

import { useMemo } from "react";
import { Plane, Said } from "../ana-complex/plane";
import { kept, Scrub } from "../kit";
import { digits, forms, j, PRIMES, type Form } from "./shapes-of";
import "./shapes.css";

const own = kept({ i: PRIMES.indexOf(23), k: 1 });
const [W, H] = [460, 344];
const [X, WIDE] = [230, 300]; // the strip: its middle, and the length of 1 in it
const CELL = 2300; // the area of a cell of the lattice, so that every shape shows about as many points

/** The place of a point of the upper half plane, with the height drawn as its square root, so that high points find room. */
const spot = (re: number, im: number) => ({ x: +(X + re * WIDE).toFixed(1), y: +(470 - Math.sqrt(im) * 160).toFixed(1) });
/** The lower edge of the strip, an arc of the circle with radius 1. */
const EDGE = Array.from({ length: 21 }, (_, i) => spot(i / 20 - 0.5, Math.sqrt(1 - (i / 20 - 0.5) ** 2))).map(({ x, y }) => `${x} ${y}`);

function Lattice({ f: [a, b], p }: { f: Form; p: number }) {
  const [re, im] = [-b / (2 * a), Math.sqrt(p) / (2 * a)];
  const s = Math.sqrt(CELL / im);
  const [cx, cy] = [W / 2, H / 2];
  const at = (m: number, n: number) => [cx + (m + n * re) * s, cy - n * im * s];
  const dots = [];
  for (let n = -Math.ceil(cy / (im * s)); n * im * s < cy; n++)
    for (let m = -Math.ceil(cx / s) - Math.ceil(Math.abs(n * re)) - 1; m <= Math.ceil(cx / s) + Math.ceil(Math.abs(n * re)) + 1; m++) {
      const [x, y] = at(m, n);
      if (x > 8 && x < W - 8 && y > 10 && y < H - 10) dots.push(<circle key={`${m} ${n}`} className="no-point" cx={x.toFixed(1)} cy={y.toFixed(1)} r={4.5} />);
    }
  const corners = [at(0, 0), at(1, 0), at(1, 1), at(0, 1)].map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`);
  return (
    <>
      <rect className="pl-fill" x={2} y={4} width={456} height={336} rx={14} />
      {dots}
      <path className="no-side" d={`M${corners.join("L")}Z`} />
    </>
  );
}

const Number3 = ({ v }: { v: bigint }) => {
  const d = digits(v);
  return (
    <>
      {d.whole}
      <span>.{d.rest}</span>
    </>
  );
};

/** The reader takes a prime p, and sees the shapes of the ideals for sqrt(-p). With `show=j`, also the number j of the shape. */
export default function Shapes({ show = "shape" }: { show?: "shape" | "j" }) {
  const { i, k } = own.use();
  const p = PRIMES[i];
  const all = useMemo(() => forms(p), [p]);
  const h = all.length;
  const now = Math.min(k, h);
  const f = all[now - 1];
  const value = useMemo(() => (show === "j" ? j(f) : null), [show, f]);
  const one = h === 1;
  return (
    <>
      <p>
        {show === "shape" ? "Take a prime number p that leaves the remainder 3 on division by 4. On the left every shape of an ideal is one point. On the right you see the lattice of one of them." : "Your prime p again. Now each shape has its number j."}
      </p>
      <div className="duo duo--even">
        <Plane still label={`${h} ${one ? "shape" : "shapes"} of ideals for p = ${p}`}>
          {() => (
            <>
              <path className="no-region" d={`M${X - WIDE / 2} 6L${EDGE.join("L")}L${X + WIDE / 2} 6`} />
              {all.map(([a, b], m) => {
                const { x, y } = spot(-b / (2 * a), Math.sqrt(p) / (2 * a));
                return <circle key={m} className={m === now - 1 ? "no-point no-point--here" : "no-point"} cx={x} cy={y} r={m === now - 1 ? 9 : 6} />;
              })}
            </>
          )}
        </Plane>
        <Plane still label={`The lattice of shape ${now}`}>
          {() => <Lattice f={f} p={p} />}
        </Plane>
      </div>
      <Said tall={show === "j" ? "10em" : "7em"}>
        <p>
          p = <Scrub value={i} min={0} max={PRIMES.length - 1} label="The prime p" show={(v) => String(PRIMES[v])} on={(v) => own.set({ i: v, k: 1 })} />
          {!one && (
            <>
              , and shape <Scrub value={now} min={1} max={h} label="The shape" on={(v) => own.set({ k: v })} /> of {h}
            </>
          )}
        </p>
        {value && (
          <p className="no-j">
            j = <Number3 v={value[0]} />
            {!digits(value[1]).zero && (
              <>
                {value[1] < 0n ? " − " : " + "}
                <Number3 v={value[1] < 0n ? -value[1] : value[1]} /> i
              </>
            )}
          </p>
        )}
        <p className="big">
          {one
            ? show === "j"
              ? "One shape, and j is an integer."
              : `Only one shape. Every ideal for √−${p} is the whole ring, turned and stretched.`
            : show === "j"
              ? `${h} shapes, and this j is no integer.`
              : now === 1
                ? `${h} shapes. This is the ring itself.`
                : `${h} shapes. This one cannot be got from the ring by turning and stretching.`}
        </p>
        {show === "j" && one && p === 3 && <p>For p = 3 the lattice has a symmetry of order six, and j is 0.</p>}
      </Said>
    </>
  );
}
