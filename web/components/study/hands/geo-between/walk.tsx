"use client";

import { Choose, kept } from "../kit";
import { Frac, and, count } from "../nt-division/parts";
import { Dot, Line, Name, Path, Plane, Pull, type View } from "../geo-affine/plane";
import { between, hull, runs, type Pt } from "./convex";
import "./between.css";

const NIGHT: Pt[] = [[1, 2], [4, 9], [6, 3], [9, 8], [10, 2], [7, 4], [3, 4]];
const own = kept<{ path: Pt[]; x: Pt }>({ path: NIGHT, x: [7, 5] });
const GIVEN: { name: string; path: Pt[] }[] = [
  { name: "one night", path: NIGHT },
  { name: "to and fro", path: [[2, 2], [3, 9], [5, 1], [6, 9], [8, 1], [9, 8], [10, 5]] },
  { name: "on one bank", path: [[1, 1], [3, 4], [5, 2], [4, 1], [8, 1], [10, 2], [7, 3]] },
];
const VIEW: View = { x0: 0, y0: 0, w: 11, h: 11, u: 42 };
/** The river 2x + 5y = 38 runs through no place with integers x, y but (4, 6) and (9, 4). */
export const river = ([x, y]: Pt) => 2 * x + 5 * y - 38;
const LETTERS = "PQRSTUV";
const COUNT = ["not once", "once", "twice", "three times", "four times", "five times", "six times", "seven times"];

/** Seven places of a dog, to pull: how often it swims through the river (`count`), and the hull of the places with a point to look for in it (`hull`). */
export default function Walk({ show = "count" }: { show?: "count" | "hull" }) {
  const { path, x } = own.use();
  const { signs, crossed } = runs(path, river);
  const wet = signs.flatMap((s, i) => (s ? [] : [i]));
  const n = crossed.filter(Boolean).length;
  const put = (i: number, p: Pt) => own.set({ path: path.map((o, j) => (j === i ? p : o)) });
  const h = hull(path);
  const r = between(path, x);
  const name = (p: Pt) => LETTERS[path.findIndex((o) => String(o) === String(p))];
  const inside = r && "from" in r ? r : null;
  return (
    <>
      <p>{show === "count" ? "Seven places, from P to V and back to P. Pull them, also over the river." : "The same seven places. Pull the light point: is it between them? You may still pull the places."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.path) === String(path))} on={(i) => own.set({ path: GIVEN[i].path })} label="A night to begin with" />
      <div className="duo">
        <Plane
          view={VIEW}
          label={show === "count" ? "The path of the dog, and the river" : "Seven places and their convex hull"}
          over={(svg) => (
            <>
              {path.map((p, i) => (
                <Pull key={i} svg={svg} view={VIEW} p={p} label={`The place ${LETTERS[i]}`} on={(p) => put(i, p)} />
              ))}
              {show === "hull" && <Pull svg={svg} view={VIEW} p={x} kind="b" label="The point" on={(x) => own.set({ x })} />}
            </>
          )}
        >
          {show === "count" ? (
            <>
              <Path view={VIEW} is="pale" fill p={[[-1, 8], [12, 2.8], [12, 12], [-1, 12]]} />
              <path className="geo-river" d="M-42 126L504 344.4" />
              <Path view={VIEW} p={[...path, path[0]]} />
              {path.map((p, i) => {
                const e = path[(i + 1) % 7];
                if (!crossed[i]) return null;
                const t = river(p) / (river(p) - river(e));
                return <Dot key={i} view={VIEW} open p={[p[0] + t * (e[0] - p[0]), p[1] + t * (e[1] - p[1])]} />;
              })}
            </>
          ) : (
            <>
              {h.length > 2 && <Path view={VIEW} p={h} fill />}
              <Path view={VIEW} p={[...h, h[0]]} is="pale" />
              {inside && inside.from.length > 1 && <Path view={VIEW} p={[...inside.from, inside.from[0]]} is="other" />}
              {r && "edge" in r && <Line view={VIEW} a={r.edge[0]} b={r.edge[1]} is="goal" />}
            </>
          )}
          {path.map((p, i) => (
            <Name key={i} view={VIEW} p={p}>
              {LETTERS[i]}
            </Name>
          ))}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {show === "count" ? (
            wet.length ? (
              <>
                <p className="big">
                  {and(wet.map((i) => LETTERS[i]))} {wet.length > 1 ? "lie" : "lies"} in the middle of the river.
                </p>
                <p>There one cannot say on which bank the dog is, and the theorem leaves this out. Pull the place to dry ground.</p>
              </>
            ) : (
              <>
                <p className="big">The dog swims {COUNT[n]}.</p>
                <p>
                  The banks of P to V, and P once more: <span style={{ whiteSpace: "nowrap" }}>{[...signs, signs[0]].map((s) => (s > 0 ? "+" : "−")).join(" ")}</span>.
                </p>
                <p>
                  {n
                    ? `The sign changes ${COUNT[n]}. Half of the changes lead to the + bank and half of them back.`
                    : "The sign never changes, and 0 is even too."}
                  {n === 6 ? " With seven places it cannot be more, for seven is odd." : ""}
                </p>
              </>
            )
          ) : inside ? (
            <>
              <p className="big">{inside.from.length === 1 ? `It is the place ${name(inside.from[0])} itself.` : "It is in the hull."}</p>
              {inside.from.length > 1 && (
                <p>
                  It is{" "}
                  {inside.from.map((p, i) => (
                    <span key={i} style={{ whiteSpace: "nowrap" }}>
                      {i > 0 && " + "}
                      <Frac a={inside.weights[i]} b={inside.of} /> <i>{name(p)}</i>
                    </span>
                  ))}
                  , an average with positive weights.
                </p>
              )}
              <p>{inside.from.length === 1 ? "Its weight is 1, and all others are 0." : `Of the seven places ${count(inside.from.length, "place")} ${inside.from.length === 1 ? "is" : "are"} enough here. The others have the weight 0.`}</p>
            </>
          ) : (
            <>
              <p className="big">It is not in the hull.</p>
              <p>{r && "edge" in r ? `The line through ${name(r.edge[0])} and ${name(r.edge[1])} proves it. All seven places are on one side of it or on it, and your point is on the other side. An average with weights that are not negative cannot get there.` : "All seven places are on one line, or at one point, and your point is not between them."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
