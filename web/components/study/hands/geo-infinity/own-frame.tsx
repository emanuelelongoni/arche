"use client";

import { Choose, kept, signed } from "../kit";
import { num, type Pt } from "../geo-affine/exact";
import { Dot, Name, Path, Plane, Pull, Rat, type View } from "../geo-affine/plane";
import { back, factorsOf, forth, whole, type Four } from "./picture";

const own = kept<{ frame: Four; boat: Pt }>({ frame: [[1, 2], [10, 1], [9, 8], [2, 11]], boat: [6, 5] });
const GIVEN: { name: string; frame: Four; boat: Pt }[] = [
  { name: "from the left", frame: [[1, 2], [10, 1], [9, 8], [2, 11]], boat: [6, 5] },
  { name: "from below", frame: [[1, 1], [11, 1], [8, 9], [4, 9]], boat: [6, 5] },
  { name: "far away", frame: [[2, 2], [9, 3], [10, 10], [3, 9]], boat: [6, 6] },
];
const VIEW: View = { x0: 0, y0: 0, w: 12, h: 12, u: 32 };
const FRONT: View = { x0: -1, y0: -2.5, w: 12, h: 12, u: 32 };
const LETTERS = ["A", "B", "C", "D"];
const PARTS = [0, 1, 2, 3, 4];

/** The photograph of a frame: the reader pulls its corners and a boat, and sees where the boat is in the painting. */
export default function OwnFrame() {
  const { frame, boat } = own.use();
  const f = factorsOf(frame);
  const good = f && whole(f.exact);
  const at = f && good ? back(frame, f.exact, boat) : null;
  const inside = !!at && at.every((x) => x.n >= 0n && x.n <= x.d);
  const line = (a: [number, number], b: [number, number]): Pt[] | null => {
    const [p, r] = [forth(frame, f!.exact, ...a), forth(frame, f!.exact, ...b)];
    return p && r && [p, r];
  };
  const front = (u: number, v: number): Pt => [10 * u, 7 * v];
  const grid = good ? PARTS.flatMap((i) => [line([i / 4, 0], [i / 4, 1]), line([0, i / 4], [1, i / 4])].flatMap((p, k) => (p ? [{ p, i, k }] : []))) : [];
  return (
    <>
      <p>Left is a photograph of a painting. Pull the corners of the frame, and pull the boat. Right is the painting from the front. Both show the same lines, at each quarter of the width and of the height.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.frame) === String(frame))} on={(i) => own.set({ frame: GIVEN[i].frame, boat: GIVEN[i].boat })} label="A photograph to begin with" />
      <div className="geo-pair">
        <Plane
          view={VIEW}
          grid={false}
          label="The photograph of the frame, with the boat"
          over={(svg) => (
            <>
              {frame.map((p, i) => (
                <Pull key={i} svg={svg} view={VIEW} p={p} label={`The corner ${LETTERS[i]}′`} on={(p) => own.set({ frame: frame.map((o, j) => (j === i ? p : o)) as Four })} />
              ))}
              <Pull svg={svg} view={VIEW} p={boat} step={0.5} kind="b" label="The boat" on={(boat) => own.set({ boat })} />
            </>
          )}
        >
          {good && <Path view={VIEW} p={frame} fill />}
          {grid.map(({ p, i, k }) => (
            <Path key={`${i} ${k}`} view={VIEW} p={p} is={i % 4 ? "pale" : undefined} />
          ))}
          {!good && <Path view={VIEW} p={[...frame, frame[0]]} is="dash" />}
          {frame.map((p, i) => (
            <Name key={i} view={VIEW} p={p} dx={i === 1 || i === 2 ? 18 : -18} dy={i < 2 ? 22 : -12}>
              {LETTERS[i]}′
            </Name>
          ))}
        </Plane>
        <Plane view={FRONT} grid={false} label="The painting from the front">
          <Path view={FRONT} p={[front(0, 0), front(1, 0), front(1, 1), front(0, 1)]} fill />
          {PARTS.map((i) => (
            <g key={i}>
              <Path view={FRONT} p={[front(i / 4, 0), front(i / 4, 1)]} is={i % 4 ? "pale" : undefined} />
              <Path view={FRONT} p={[front(0, i / 4), front(1, i / 4)]} is={i % 4 ? "pale" : undefined} />
            </g>
          ))}
          {at && <Dot view={FRONT} p={front(num(at[0]), num(at[1]))} open r={9} />}
          {["A", "B", "C", "D"].map((n, i) => (
            <Name key={n} view={FRONT} p={front(i === 1 || i === 2 ? 1 : 0, i > 1 ? 1 : 0)} dx={i === 1 || i === 2 ? 16 : -16} dy={i < 2 ? 22 : -10}>
              {n}
            </Name>
          ))}
        </Plane>
      </div>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        {!f ? (
          <>
            <p className="big">Three of the corners lie on one line.</p>
            <p>The frame is not seen like this, unless one stands in the plane of the painting. Pull a corner away.</p>
          </>
        ) : (
          <>
            {good && at ? (
              <p className="big">
                The boat is at <Rat v={at[0]} /> of the width and <Rat v={at[1]} /> of the height.
              </p>
            ) : (
              <p className="big">No photograph of a whole frame looks like this.</p>
            )}
            <p>
              The map sends <i>a</i>, <i>b</i> and <i>d</i> to {f.whole.map(signed).join(", ").replace(/, ([^,]*)$/, " and $1")} times <i>a</i>′, <i>b</i>′ and <i>d</i>′, and <i>c</i> to {f.whose === 1 ? "" : `${signed(f.whose)} times `}
              <i>c</i>′.{" "}
              {!good
                ? "These heights do not all have the same sign. So somewhere in the frame the height is 0, and that point has no place in the picture."
                : f.whole.every((x) => x === f.whose)
                  ? "All the factors are equal. So this map is affine, and the middle stays in the middle."
                  : !inside
                    ? "The boat has left the frame. It lies on the wall, and the same map tells where."
                    : "A larger height means farther away, and there the quarters look smaller."}
            </p>
          </>
        )}
      </div>
    </>
  );
}
