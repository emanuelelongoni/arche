"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { at, axes, BASIS, det, marks, motions, name, places, send, U, type Choice, type Motion, type Pair, type Shape } from "./patterns";
import "./pattern.css";

const [W, H, S] = [600, 440, 180];
const TURNS = [1, 2, 3, 4, 6] as const;
const SAID = ["none", "halves", "thirds", "quarters", "sixths"];
const R2 = (v: number) => Math.round(v * 100) / 100;
const px = ([x, y]: Pair): Pair => [R2(W / 2 + S * x), R2(H / 2 - S * y)];
const FOOT = "M-4 -17C5 -21 13 -13 10 -3C8 3 8 6 8 10C8 18 -3 19 -5 12C-6 6 -10 0 -11 -5C-12 -11 -9 -15 -4 -17Z";
/** A place for the foot at which it touches no other foot, whatever is chosen besides. */
const clear = (c: Choice): Pair =>
  c.turns === 1 ? [0, 0.24]
  : c.turns === 2 ? (c.shape === "rhombus" ? [0.13, 0.13] : [0.13, 0.32])
  : c.turns === 3 ? (c.over === "across" ? [0.33, 0] : [0.5, 0.12])
  : c.turns === 4 ? [0.1, 0.25]
  : [0.28, 0.28];
const FIRST: Choice = { turns: 4, shape: "square", over: "along", x: [6, 6] };

/** Where the origin may go, in words. */
const goes = (turns: number, shape: Shape) =>
  turns === 1 ? ["to itself", "half a shift along the line"]
  : turns === 2 ? ["to itself", "half the first shift", "half the second", "half of both"]
  : turns === 3 ? ["to itself", "to the middle of a triangle", "to the middle of its neighbour"]
  : ["to itself", "to the middle of a square"].slice(0, places(turns as Choice["turns"], shape).length);

const list = (n: number[]) => (n.length ? n.join(", ") : "none");

/** The linear part of a motion as numbers for an SVG transform, where y runs downwards. */
function matrix(shape: Shape, g: Motion): string {
  const [[a, c], [b, d]] = BASIS[shape]; // first shift (a, c), second (b, d)
  const n = a * d - b * c;
  const col = (e: Pair): Pair => {
    const [u, v] = [(e[0] * d - e[1] * b) / n, (e[1] * a - e[0] * c) / n];
    return at(shape, [U * (g.A[0][0] * u + g.A[0][1] * v), U * (g.A[1][0] * u + g.A[1][1] * v)]);
  };
  const [e, f] = [col([1, 0]), col([0, -1])];
  return [e[0], -e[1], f[0], -f[1]].map((v) => Math.round(v * 1e4) / 1e4 + 0).join(" ");
}

/** A regular polygon for a centre, a lens for half turns. */
const sign = (order: number) =>
  order === 2 ? "M0 -9Q7 0 0 9Q-7 0 0 -9Z" : `M${Array.from({ length: order }, (_, i) => [R2(9 * Math.sin((2 * Math.PI * i) / order)), R2(-9 * Math.cos((2 * Math.PI * i) / order))].join(" ")).join("L")}Z`;

export default function OwnPattern() {
  const [c, set] = useState(FIRST);
  const [foot, put] = useState(clear(FIRST));
  const [shown, show] = useState(true);
  const svg = useRef<SVGSVGElement>(null);
  /** Another set of turns or another net: the foot goes to a clear place. */
  const choose = (next: Choice) => {
    set(next);
    put(clear(next));
  };
  const turn = (i: number) => {
    const turns = TURNS[i];
    const shape: Shape = turns === 4 ? "square" : turns === 3 || turns === 6 ? "triangles" : c.shape === "rhombus" ? "rhombus" : "rectangle";
    choose({ turns, shape, over: turns !== 3 && c.over === "across" ? "along" : c.over, x: [0, 0] });
  };
  const { all, extra } = motions(c);
  const drawn = extra ? motions({ ...c, over: "none" }).all : all;
  const spots = places(c.turns, c.shape);
  const spot = Math.max(0, spots.findIndex((p) => p.join() === c.x.join()));
  const kind = extra ? "" : name(all);
  const m = extra ? null : marks(all);
  const origin = !extra && c.over !== "none" && spot > 0 && c.turns > 1 ? name(motions({ ...c, x: [0, 0] }).all) : "";

  // The foot in the coordinates of the shifts, and all its images in the window.
  const [[a, a2], [b, b2]] = BASIS[c.shape];
  const n = a * b2 - b * a2;
  const own: Pair = [(U * (foot[0] * b2 - foot[1] * b)) / n, (U * (foot[1] * a - foot[0] * a2)) / n];
  const window = (p: Pair, more: number) => p[0] > -more && p[0] < W + more && p[1] > -more && p[1] < H + more;
  const shifts = Array.from({ length: 169 }, (_, i): Pair => [(i % 13) - 6, Math.floor(i / 13) - 6]);
  const feet = drawn.flatMap((g, k) => {
    const [p, how] = [send(g, own), matrix(c.shape, g)];
    return shifts.map(([i, j]) => ({ k: `${k},${i},${j}`, over: det(g.A) < 0, how, p: px(at(c.shape, [p[0] + i * U, p[1] + j * U])), first: k === 0 && !i && !j })).filter((f) => window(f.p, 24));
  });
  const centres = shown
    ? Array.from({ length: U * U }, (_, i): Pair => [i % U, Math.floor(i / U)]).flatMap((p) => {
        const stay = drawn.filter((g) => send(g, p).every((v, i) => (v - p[i]) % U === 0));
        const order = stay.filter((g) => det(g.A) > 0).length;
        return order < 2 ? [] : shifts.map(([i, j]) => ({ order, corner: stay.length > order, p: px(at(c.shape, [p[0] + i * U, p[1] + j * U])) })).filter((f) => window(f.p, 10));
      })
    : [];
  const lines = shown && !extra ? axes(c, all, 6) : [];
  const move = (x: number, y: number) => put([R2(clamp(x, -0.9, 0.9)), R2(clamp(y, -0.9, 0.9))]);
  const [fx, fy] = px(foot);

  return (
    <>
      <p>Put a pattern together, and drag the foot with the ring. The feet of the other colour are turned over.</p>
      <div className="own-pattern">
        <div>
          <p className="lab">Turns</p>
          <Choose names={SAID} at={TURNS.indexOf(c.turns)} on={turn} label="Turns" />
          {c.turns < 3 && (
            <>
              <p className="lab">The net of the shifts</p>
              <Choose names={["rectangles", "rhombuses"]} at={c.shape === "rhombus" ? 1 : 0} on={(i) => choose({ ...c, shape: i ? "rhombus" : "rectangle", x: [0, 0] })} label="The net of the shifts" />
            </>
          )}
          <p className="lab">A motion that turns the plane over</p>
          {c.turns === 3 ? (
            <Choose names={["none", "line along a shortest shift", "line across one"]} at={["none", "along", "across"].indexOf(c.over)} on={(i) => choose({ ...c, over: (["none", "along", "across"] as const)[i], x: [0, 0] })} label="A motion that turns the plane over" />
          ) : (
            <Choose names={["none", "one"]} at={c.over === "none" ? 0 : 1} on={(i) => set({ ...c, over: i ? "along" : "none", x: [0, 0] })} label="A motion that turns the plane over" />
          )}
          {c.over !== "none" && spots.length > 1 && (
            <>
              <p className="lab">It carries the origin</p>
              <Choose names={goes(c.turns, c.shape)} at={spot} on={(i) => set({ ...c, x: spots[i] })} label="It carries the origin" />
            </>
          )}
        </div>
        <div>
          <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art pattern" role="group" aria-label={extra ? "Only the turns and shifts" : `A piece of the pattern ${kind}`}>
            <svg width={W} height={H} viewBox={`0 0 ${W} ${H}`}>
              {lines.map((l, i) => {
                const [p, q] = [px([l.p[0] - 9 * l.d[0], l.p[1] - 9 * l.d[1]]), px([l.p[0] + 9 * l.d[0], l.p[1] + 9 * l.d[1]])];
                return <path key={i} className={l.mirror ? "mirror" : "glide"} d={`M${p.join(" ")}L${q.join(" ")}`} />;
              })}
              {feet.map((f) => (
                <path key={f.k} className={`foot${f.over ? " foot--over" : ""}${extra ? " foot--pale" : ""}`} d={FOOT} transform={`matrix(${f.how} ${f.p.join(" ")}) scale(0.8)`} />
              ))}
              {centres.map((z, i) => (
                <path key={i} className={`centre${z.corner ? " centre--corner" : ""}`} d={sign(z.order)} transform={`translate(${z.p.join(" ")})`} />
              ))}
            </svg>
            <circle className="foot-ring" cx={fx} cy={fy} r={22} />
            <Grip svg={svg} x={fx} y={fy} now={Math.round(foot[0] * 100)} min={-90} max={90} says={`${Math.round(foot[0] * 100)}, ${Math.round(foot[1] * 100)}`} kind="b" label="The foot" move={(x, y) => move((x - W / 2) / S, (H / 2 - y) / S)} nudge={(d, up) => (up ? move(foot[0], foot[1] + 0.05 * d) : move(foot[0] + 0.05 * d, foot[1]))} />
          </svg>
          <label className="lab own-pattern__marks">
            <input type="checkbox" checked={shown} onChange={(e) => show(e.target.checked)} /> show centres, mirrors, and the lines of glides (dashed)
          </label>
        </div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as CSSProperties}>
        {m ? (
          <>
            <p className="big">
              This is <b>{kind}</b>.
            </p>
            <p>
              Orders of the centres on no mirror: {list(m.free)}. Orders of the centres on mirrors: {list(m.corners)}. Number of borders: {m.borders}.
              {c.over !== "none" && !m.borders && " The plane is turned over, and there is no mirror."}
            </p>
            {origin === kind && <p>One gets the same kind if the origin goes to itself. A shift of the origin carries one group of motions to the other. If the foot moves by the same shift, so does the whole picture.</p>}
            {kind === "pmg" && <p>There are mirrors in one direction, and only glides in the other.</p>}
          </>
        ) : (
          <>
            <p className="big">There is no such pattern.</p>
            <p>Done twice, this motion is a shift that is not among the shifts of the net. The picture shows only the turns and shifts.</p>
          </>
        )}
      </div>
    </>
  );
}
