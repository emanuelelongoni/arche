"use client";

import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Arrow, Dot, Line, Plane, Pull, outside, type View } from "../geo-affine/plane";
import { Flag } from "./flag";
import { cos, kindOf, sin, type Move, type Pt } from "./moves";

const own = kept<{ to: Pt; turn: number; over: boolean; seen: string[] }>({ to: [4, 1], turn: 60, over: false, seen: ["turn"] });
const VIEW: View = { x0: -7, y0: -7, w: 14, h: 14, u: 32 };
const KINDS = ["shift", "turn", "reflection", "glide"];

/** A flag and its copy, put anywhere: which one move takes one to the other. */
export default function WhichKind() {
  const { to, turn, over, seen } = own.use();
  const f: Move = { turn, over, by: to };
  const k = kindOf(f);
  const put = (x: Partial<{ to: Pt; turn: number; over: boolean }>) => {
    const n = { to, turn, over, ...x };
    const kind = kindOf({ turn: n.turn, over: n.over, by: n.to }).kind;
    own.set({ ...x, seen: seen.includes(kind) ? seen : [...seen, kind] });
  };
  const found = KINDS.filter((x) => seen.includes(x));
  return (
    <>
      <p>
        Put the orange copy of the flag where you like. Pull its foot, and turn it by <Scrub value={turn} min={0} max={345} step={15} px={9} label="How far the copy is turned" show={(v) => `${v}°`} on={(turn) => put({ turn })} />. One move takes the green flag to it. Which?
      </p>
      <Choose names={["not turned over", "turned over first"]} at={over ? 1 : 0} on={(i) => put({ over: i === 1 })} label="The copy" />
      <div className="duo">
        <Plane view={VIEW} label="A flag and its copy, with the centre or the line of the move" over={(svg) => <Pull svg={svg} view={VIEW} p={to} kind="b" label="The foot of the copy" on={(to) => put({ to })} />}>
          {"line" in k && <Line view={VIEW} is="dash" a={k.at} b={[k.at[0] + cos(k.line), k.at[1] + sin(k.line)]} />}
          <Flag view={VIEW} f={{ turn: 0, over: false, by: [0, 0] }} />
          {k.kind === "glide" && <Flag view={VIEW} f={{ ...f, by: [to[0] - k.along[0], to[1] - k.along[1]] }} is="pale" />}
          <Flag view={VIEW} f={f} is="other" />
          {k.kind === "shift" && <Arrow view={VIEW} a={[0, 0]} b={to} />}
          {k.kind === "glide" && <Arrow view={VIEW} a={k.at} b={[k.at[0] + k.along[0], k.at[1] + k.along[1]]} />}
          {k.kind === "turn" && <Dot view={VIEW} p={k.centre} open r={8} />}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {k.kind === "nothing" ? "Nothing has moved." : k.kind === "shift" ? "It is a shift." : k.kind === "turn" ? `It is a turn by ${turn}°.` : k.kind === "reflection" ? "It is a reflection." : "It is a glide."}
          </p>
          <p>
            {k.kind === "nothing"
              ? "The copy lies on the flag. This move is one of the symmetries of every figure."
              : k.kind === "shift"
                ? "No point stays, for every point goes on by the same arrow."
                : k.kind === "turn"
                  ? `Exactly one point stays, the hollow one at (${dec(k.centre[0])}, ${dec(k.centre[1])}). ${outside(VIEW, [{ name: "It", p: k.centre }]) ?? ""}`
                  : k.kind === "reflection"
                    ? "The points of the dashed line stay, and no others."
                    : `First the reflection in the dashed line, which leads to the pale flag. Then a shift along this line by ${dec(Math.hypot(...k.along))}. No point stays.`}
          </p>
          <p>
            {found.length === 4 ? "You have made all four kinds. There is no fifth." : `You have made ${found.length ? found.map((x) => `a ${x}`).join(", ").replace(/, ([^,]*)$/, " and $1") : "none of the kinds"} so far, of four kinds.`}
          </p>
        </div>
      </div>
    </>
  );
}
