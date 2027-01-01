"use client";

import { useRef, type ReactNode } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { Board } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { X, Y, areas, block, drawn, limit, limitArea, over, pieces, roofed, type Block } from "./blocks";
import "./measure.css";

const GIVEN: (Block & { name: string })[] = [
  { name: "up", a: 1, b: -1, goes: false },
  { name: "away", a: 0, b: 0, goes: true },
  { name: "flat", a: -1, b: 1, goes: false },
  { name: "up, but thinner", a: 0.5, b: -1, goes: false },
];
/** The reader's own block: how its height and its width go with the number of the step, and whether it goes away. */
const own = kept({ k: { a: 1, b: -1, goes: false } as Block, n: 3, x: 0.3 });
/** A number that is not 0 is never shown as 0. */
const seen = (v: number) => num(v, v > 0 && v < 0.1 ? Math.ceil(-Math.log10(v)) + 1 : 3);
const about = (v: number) => (Math.abs(Number(seen(v)) - v) > 1e-12 ? `about ${seen(v)}` : seen(v));
const power = (e: number): ReactNode =>
  e === 0 ? "1" : (
    <>
      <i>n</i>
      {e !== 1 && <sup>{num(e, 1)}</sup>}
    </>
  );

/** A block that moves step by step: first only watched from one place (`wait`), then under its lowest roof (`roof`). */
export default function OwnBlock({ show = "wait" }: { show?: "wait" | "roof" }) {
  const { k, n, x } = own.use();
  const box = useRef<SVGSVGElement>(null);
  const roofs = show === "roof";
  const now = block(k, n);
  const [A, L, M] = [now.height * (now.to - now.from), areas(k), limitArea(k)];
  const here = over(k, n, x);
  const far = k.b === 0 && !k.goes && x >= 1 ? 0 : limit(k);
  const set = (c: Partial<Block>) => own.set({ k: { ...k, ...c } });
    const top = pieces(k, 11, 7);
  const lost = L > M;
  const good = roofed(k);
  const fate =
    L === Infinity && M === Infinity
      ? "The areas pass every bound, and the area under the limit is infinite too."
      : lost
        ? `The areas ${L === Infinity ? "pass every bound" : `tend to 1`}, but at every place the height tends to 0. So the limit has the area 0, and ${L === Infinity ? "more and more" : "the whole area"} is lost.`
        : L === 0
          ? "The areas tend to 0, and so does the height at every place. Nothing is lost."
          : "The block stays as it is, and nothing is lost.";
  const shape = drawn(now);
  // From step 11 on a block that goes away stands to the right of the picture.
  const thin = shape.width < 2 && now.from < 11;
  return (
    <>
      <p>{roofs ? "Your block again. The brown line is the lowest roof over all its steps, not only over those that you have seen. Where it leaves the picture at the top, the roof is higher than the picture, or infinite." : "Your own block. Say how high and how wide it is in step n, put yourself under it with the point, and let the steps go by."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === k.a && g.b === k.b && g.goes === k.goes)} on={(i) => own.set({ k: { a: GIVEN[i].a, b: GIVEN[i].b, goes: GIVEN[i].goes } })} label="A block to begin with" />
      <Board
        w={700}
        h={300}
        box={box}
        label={`Step ${n}: the block is ${about(now.height)} high and ${about(now.to - now.from)} wide`}
        over={!roofs && <Grip svg={box} x={X(x)} y={270} now={x} min={0} max={10.8} says={`x = ${num(x, 1)}`} kind="b" label="Your place" move={(u) => own.set({ x: clamp(Math.round((u - 40) / 6) / 10, 0, 10.8) })} nudge={(d) => own.set({ x: clamp(Math.round(x * 10 + d) / 10, 0, 10.8) })} />}
      >
        {Array.from({ length: Math.min(n - 1, 30) }, (_, i) => (
          <rect key={i} className="msr-past" {...drawn(block(k, i + 1))} />
        ))}
        <rect className={thin ? "msr-now msr-now--thin" : "msr-now"} {...shape} />
        {roofs && <path className="pl-line pl-line--b" d={`M${X(0)} ${Y(0)}${top.map((o) => `V${Y(o.height)}H${X(o.to)}`).join("")}`} />}
        {thin && <path className="msr-where" d={`M${shape.x + shape.width / 2} 270V${shape.y}`} />}
        <path className="pl-axes" d="M0 270H700" />
        {[0, 1, 5, 10].map((v) => (
          <text key={v} x={X(v)} y={294}>
            {v}
          </text>
        ))}
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
        <p>
          In step <i>n</i> it has the height <i>n</i> to the power of <Scrub value={k.a} min={-2} max={2} step={0.5} px={18} label="The power in the height" on={(a) => set({ a })} />, the width <i>n</i> to the power of <Scrub value={k.b} min={-2} max={1} step={0.5} px={18} label="The power in the width" on={(b) => set({ b })} />, and it stands{" "}
          <button type="button" className="drill__link" onClick={() => set({ goes: !k.goes })}>
            {k.goes ? "at n" : "at 0"}
          </button>
          . Now it is step <Scrub value={n} min={1} max={40} label="The step" on={(v) => own.set({ n: v })} />.
        </p>
        {roofs ? (
          <>
            <p className="big">The area under the roof is {good ? "finite" : "infinite"}.</p>
            <p>
              {good
                ? `So nothing can be lost. ${fate}`
                : lost || M === Infinity
                  ? `So the theorem promises nothing. ${fate}`
                  : `So the theorem promises nothing. ${fate} The roof is enough, but one can be lucky without it.`}
            </p>
          </>
        ) : (
          <>
            <p className="big">
                            The area is {about(A)}. Over you the height is {here ? about(now.height) : 0}.
            </p>
            <p>
              {x === 0 ? `${k.goes ? "No block ever comes to 0, for they all stand further to the right." : "At 0 itself no block counts, for here its left end is left out."} Move a little to the right.` : far === 0 ? "" : `At your place the height ${far === 1 ? (k.b > 0 ? "is 1 from some step on" : "is always 1") : "passes every bound"}. `}
              {x > 0 && fate}
            </p>
          </>
        )}
        <p className="lab">
                    Here a block that stands at 0 is without its two ends, and one that stands at n is without its right end. On the page the blocks that go away or become flat have their ends. That changes the height at single places in single steps, but no area and no limit.
        </p>
        {thin && <p className="lab">In this step the block is too thin to be seen in the picture. The dotted line shows where it stands and how high it is.</p>}
        <p className="lab">
          The area is {power(k.a)} · {power(k.b)}{k.a !== 0 && k.b !== 0 && <> = {power(k.a + k.b)}</>}.
        </p>
      </div>
    </>
  );
}
