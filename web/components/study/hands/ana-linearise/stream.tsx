"use client";

import { useRef } from "react";
import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Arrow, Axes, Board, OwnSquare, plane } from "../ana-plane/parts";
import { ONE, add, apply, det, exp, num, same, times, trace, type Four, type Pair } from "../ana-plane/two";

const GIVEN: { name: string; H: Four }[] = [
  { name: "the drop of ink", H: [1, 0.8, 0, -1] },
  { name: "a whirl", H: [0, -1, 1, 0] },
  { name: "a source", H: [0.6, -0.8, 0.8, 0.4] },
  { name: "a sink", H: [-1, 0, 0.5, -0.5] },
];
/** The reader's own matrix: how much each edge grows and leans, and later the law of a stream. */
const own = kept({ H: GIVEN[0].H, t: 0.1, time: 0.6 });
const BOX: Pair[] = [[0, 0], [1, 0], [1, 1], [0, 1]];
const FIELD = [-2, -1, 0, 1, 2].flatMap((y) => [-2, -1, 0, 1, 2].map((x): Pair => [x, y]));

/** The unit square after 1 + tH (`edges`), and the same square carried by the stream with the velocity Hx (`stream`). */
export default function Stream({ show = "edges" }: { show?: "edges" | "stream" }) {
  const { H, t, time } = own.use();
  const box = useRef<SVGSVGElement>(null);
  const flows = show === "stream";
  const now = flows ? time : t;
  const M = flows ? exp(times(now, H)) : add(ONE, times(now, H));
  const p = flows ? plane(230, 210, 78) : plane(110, 310, 190);
  const [area, tr, d] = [det(M), trace(H), det(H)];
  return (
    <>
      <p>{flows ? "Your matrix again, now as the law of a stream: at the place x the water has the velocity Ax. Let time pass." : "Take a matrix H of your own. Its first column says how the lower edge of the square changes, its second one how the left edge does."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.H, H))} on={(i) => own.set({ H: GIVEN[i].H })} label="A matrix to begin with" />
      <div className="duo">
        <Board box={box} label={`The unit square and its image. The area is ${dec(area, 3)}`}>
          <Axes p={p} />
          {flows &&
            FIELD.map((x) => {
              const [u, v] = times2(0.22, apply(H, x));
              return <Arrow key={x.join(" ")} p={p} from={x} to={[x[0] + u, x[1] + v]} kind="c" />;
            })}
          <path className="pl-fill pl-fill--none" d={`${p.path(BOX)}Z`} />
          <path className="pl-fill" d={`${p.path(BOX.map((x) => apply(M, x)))}Z`} />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            <i>{flows ? "A" : "H"}</i> = <OwnSquare of={H} on={(x) => own.set({ H: x })} min={-1.5} max={1.5} step={0.1} show={(v) => dec(v, 1)} name={flows ? "A" : "H"} />
          </p>
          <p>
            <i>t</i> = <Scrub value={now} min={0} max={flows ? 1.5 : 0.5} step={flows ? 0.1 : 0.01} label={flows ? "Time" : "How large the step is"} show={(v) => dec(v, flows ? 1 : 2)} on={(v) => own.set(flows ? { time: Math.round(v * 10) / 10 } : { t: Math.round(v * 100) / 100 })} />
          </p>
          <p className="big">The area is {num(area, flows ? 3 : 4)}.</p>
          {flows ? (
            <p>
              The trace is {num(tr, 1)}, and <i>e</i> to the power of {dec(now, 1)} · {tr < -1e-9 ? `(${num(tr, 1)})` : num(tr, 1)} is {num(Math.exp(now * tr), 3)}.{" "}
              {Math.abs(tr) < 1e-9 ? "So the area stays 1 at every time, whatever becomes of the shape." : `So the area ${tr > 0 ? "grows" : "shrinks"} at the rate ${num(Math.abs(tr), 1)}, of what is there at each moment.`}
            </p>
          ) : (
            <p>
              1, and {num(now * tr, 4)} from the two strips, and {num(now * now * d, 4)} from the rest. The entries that make the square lean, {num(H[1], 1)} and {num(H[2], 1)}, count only in the rest.{" "}
              {Math.abs(tr) < 1e-9 ? "Here the two strips cancel." : "Make t ten times smaller, and the rest becomes a hundred times smaller."}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
const times2 = (t: number, [x, y]: Pair): Pair => [t * x, t * y];
