"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { Dot, Line, Name, Path, Plane, Pull, outside, type View } from "../geo-affine/plane";
import { act, cos, kindOf, mirrors, near, sin, type Move, type Pt } from "./moves";

/** Five trees, the first at (0, 0) of the sheet. */
const TREES: Pt[] = [[0, 0], [3, 1], [1, 3], [4, 4], [-1, 2]];
const HERE: Pt = [-4, 0];
const ANNA = TREES.map(([x, y]): Pt => [x + HERE[0], y + HERE[1]]);
const own = kept<{ to: Pt; turn: number; over: boolean; done: number }>({ to: [5, 0], turn: 45, over: false, done: 0 });
const VIEW: View = { x0: -10, y0: -6, w: 21, h: 12, u: 34 };
const TIMES = ["no mirror", "one mirror", "two mirrors", "three mirrors"];

/** Two plans of the same trees, one laid on the other by mirrors, tree after tree. */
export default function OwnMirrors() {
  const { to, turn, over, done } = own.use();
  const f: Move = { turn, over, by: to };
  const ben = TREES.map((p) => act(f, p));
  const steps = mirrors(ben, ANNA);
  const used = steps.flatMap((s, i) => (s.mirror ? [{ mirror: s.mirror, after: s.after, tree: i + 1 }] : []));
  const k = clamp(done, 0, used.length);
  const now = k ? ben.map((p) => act(used[k - 1].after, p)) : ben;
  const right = now.flatMap((p, i) => (near(p, ANNA[i]) ? [i + 1] : []));
  const next = used[k];
  const line = next && kindOf(next.mirror);
  const web = (p: Pt[]) => [p[0], p[1], p[3], p[2], p[4], p[0]];
  return (
    <>
      <p>
        Green is the plan of Anna, orange the one of Ben. Pull his sheet by the tree 1 and turn it by <Scrub value={turn} min={-180} max={180} step={15} px={9} label="How far the sheet of Ben is turned" show={(v) => `${signed(v)}°`} on={(turn) => own.set({ turn, done: 0 })} />. Then use <Scrub value={k} min={0} max={used.length} px={30} label="How many mirrors are used" on={(done) => own.set({ done })} /> of the mirrors.
      </p>
      <Choose names={["the same side up", "drawn as a mirror image"]} at={over ? 1 : 0} on={(i) => own.set({ over: i === 1, done: 0 })} label="The plan of Ben" />
      <Plane view={VIEW} grid={false} square={false} label="Two plans of five trees, and the next mirror" over={(svg) => k === 0 && <Pull svg={svg} view={VIEW} p={to} kind="b" label="The tree 1 of Ben" on={(to) => own.set({ to })} />}>
        <Path view={VIEW} p={web(ANNA)} />
        {k > 0 && <Path view={VIEW} is="dash" p={web(k > 1 ? ben.map((p) => act(used[k - 2].after, p)) : ben)} />}
        <Path view={VIEW} p={web(now)} is="other" />
        {line && "line" in line && <Line view={VIEW} is="goal" a={line.at} b={[line.at[0] + cos(line.line), line.at[1] + sin(line.line)]} />}
        {[ANNA, now].map((ps, j) =>
          ps.map((p, i) => (
            <g key={`${j} ${i}`}>
              {(j === 0 || i > 0 || k > 0) && <Dot view={VIEW} p={p} open={j === 1} r={5} />}
              <Name view={VIEW} p={p} dx={j ? 13 : -13}>{i + 1}</Name>
            </g>
          )),
        )}
      </Plane>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p className="big">{right.length === 5 ? `Everything is in place after ${TIMES[k]}.` : next ? `The next mirror is for the tree ${next.tree}.` : ""}</p>
        <p>
          {right.length === 5
            ? used.length === 0
              ? "The plans were lying on each other from the beginning."
              : used.length % 2
                ? "This is an odd number, and each mirror turns the sheet over once. So Ben cannot do it by pushing and turning alone."
                : "Two mirrors turn the sheet over twice. So Ben can also do it without a mirror, by pushing and turning."
            : `The black line is as far from the orange tree ${next.tree} as from the green one. ${right.length ? `It goes through ${right.length > 1 ? `the trees ${right.join(" and ")}, which are` : `the tree ${right[0]}, which is`} in place already.` : "No tree is in place yet."}`}
        </p>
        <p>{right.length === 5 && used.length > 0 && used[used.length - 1].tree <= 3 ? "The trees 4 and 5 came along, although no mirror was made for them." : ""} {outside(VIEW, now.map((p, i) => ({ name: `the orange tree ${i + 1}`, p })))?.replace(/^t/, "T")}</p>
      </div>
    </>
  );
}
