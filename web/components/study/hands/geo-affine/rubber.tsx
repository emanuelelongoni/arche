"use client";

import { Scrub, kept } from "../kit";
import { q, type Pt } from "./exact";
import { Arrow, Name, Path, Plane, Pull, Rat, type View } from "./plane";

const own = kept<{ top: Pt; s: number; l: number }>({ top: [0, 1.75], s: 2, l: 8 });
const VIEW: View = { x0: -2.4, y0: -0.8, w: 16.4, h: 8.6, u: 44 };

/** A stick and a tree with shadows of given lengths: the reader pulls the top of the stick, and the whole picture goes with it. */
export default function Rubber() {
  const { top, s, l } = own.use();
  const t = q(l, s);
  const k = l / s;
  const foot = 13.4 - l;
  const tree: Pt = [foot + k * top[0], k * top[1]];
  const tall = tree[1] > 7.8;
  return (
    <>
      <p>
        The shadow of the stick is <Scrub value={s} min={1} max={4} px={30} label="The shadow of the stick" on={(s) => own.set({ s })} /> paces long, and that of the tree <Scrub value={l} min={1} max={9} px={26} label="The shadow of the tree" on={(l) => own.set({ l })} />. Pull the top of the stick: the sheet of rubber goes with it, and the ground stays.
      </p>
      <Plane view={VIEW} grid={false} square={false} label="A stick and a tree on level ground, with their shadows and the rays over their tops" over={(svg) => <Pull svg={svg} view={{ ...VIEW, y0: -0.8, h: 8.6, w: 4.8 }} p={top} step={0.25} edge={0.4} label="The top of the stick" on={(top) => own.set({ top: [top[0], Math.min(2.5, Math.max(0.5, top[1]))] })} />}>
        <Path view={VIEW} p={[[-3, 0], [15, 0]]} is="goal" />
        <Path view={VIEW} p={[top, [s, 0]]} is="dash" />
        <Path view={VIEW} p={[tree, [foot + l, 0]]} is="dash" />
        <Arrow view={VIEW} a={[0, 0]} b={top} />
        <Arrow view={VIEW} a={[foot, 0]} b={tree} />
        <Path view={VIEW} p={[[0, -0.12], [s, -0.12]]} is="other" />
        <Path view={VIEW} p={[[foot, -0.12], [foot + l, -0.12]]} is="other" />
        <Name view={VIEW} p={[s / 2, 0]} dx={0} dy={27}>
          {s}
        </Name>
        <Name view={VIEW} p={[foot + l / 2, 0]} dx={0} dy={27}>
          {l}
        </Name>
      </Plane>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          The tree is <Rat v={t} /> {l === s ? "stick" : "sticks"} long.
        </p>
        <p>
          In this picture the stick reaches <Rat v={q(top[1] * 4, 4)} /> {top[1] === 1 ? "pace" : "paces"} up, and the tree <Rat v={q(BigInt(top[1] * 4) * t.n, 4n * t.d)} />. Both numbers change when you pull, and their quotient does not.{" "}
          {top[0] ? "The stick leans, and the tree leans in the same way. This is an affine map as well, and it keeps the shadows." : "You may also pull the top sideways."}
          {tall && " The top of the tree is outside the drawing."}
        </p>
      </div>
    </>
  );
}
