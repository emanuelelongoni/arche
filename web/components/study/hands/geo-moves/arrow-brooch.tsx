"use client";

import { Choose, Scrub, kept } from "../kit";
import { Arrow, Dot, Line, Plane, Pull, type View } from "../geo-affine/plane";
import { brooch, cos, sin, symmetries, type Pt } from "./moves";

const own = kept<{ tail: Pt; tip: Pt; m: number; mirrored: boolean }>({ tail: [2, 1], tip: [5, 0], m: 5, mirrored: false });
const VIEW: View = { x0: -7, y0: -7, w: 14, h: 14, u: 32 };
const turnsOf = (n: number) => (n === 1 ? "one turn, the one by 0°," : `${n} turns`);
const mirrorsOf = (n: number) => (n === 0 ? "no mirror" : n === 1 ? "one mirror" : `${n} mirrors`);

/** A brooch made of one arrow and its copies: the reader orders turns and mirrors, and counts what the figure really has. */
export default function ArrowBrooch() {
  const { tail, tip, m, mirrored } = own.use();
  const all = brooch([tail, tip], m, mirrored);
  const s = symmetries(all);
  const asked = mirrored ? m : 0;
  const exact = s.turns === m && s.mirrors.length === asked;
  const radial = tail[0] * tip[1] === tail[1] * tip[0];
  return (
    <>
      <p>
        Order a brooch with <Scrub value={m} min={1} max={8} px={24} label="The number of turns" on={(m) => own.set({ m })} /> {m === 1 ? "turn" : "turns"}. It is made of one arrow and its copies. Pull the arrow by its two ends.
      </p>
      <Choose names={["without mirrors", "with mirrors"]} at={mirrored ? 1 : 0} on={(i) => own.set({ mirrored: i === 1 })} label="The order" />
      <div className="duo">
        <Plane
          view={VIEW}
          grid={false}
          label="A brooch of arrows, with the lines of its mirrors"
          over={(svg) => (
            <>
              <Pull svg={svg} view={VIEW} p={tail} label="The tail of the arrow" on={(p) => String(p) !== String(tip) && own.set({ tail: p })} />
              <Pull svg={svg} view={VIEW} p={tip} kind="b" label="The tip of the arrow" on={(p) => String(p) !== String(tail) && own.set({ tip: p })} />
            </>
          )}
        >
          {s.mirrors.map((k, i) => "line" in k && <Line key={i} view={VIEW} is="dash" a={k.at} b={[k.at[0] + cos(k.line), k.at[1] + sin(k.line)]} />)}
          {all.map((x, i) => (
            <Arrow key={i} view={VIEW} a={x[0]} b={x[1]} />
          ))}
          <Dot view={VIEW} p={[0, 0]} r={4} />
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            It has {s.turns} {s.turns === 1 ? "turn" : "turns"} and {mirrorsOf(s.mirrors.length)}.
          </p>
          <p>
            {exact
              ? `This is what you ordered, and ${all.length === 1 ? "one arrow is" : `${all.length} arrows are`} enough for it.`
              : `You ordered ${turnsOf(m)} and ${mirrorsOf(asked)}. The brooch has more, because the arrow stands in a special place. Pull it a little.`}
          </p>
          <p>
            {!mirrored && s.mirrors.length > 0 ? (m === 1 ? "The one turn is that by 0°. A single arrow always has the mirror along itself." : radial ? "The line of the arrow goes through the centre, and so this line is a mirror." : "") : s.mirrors.length ? `Turns and mirrors together are ${s.turns + s.mirrors.length} symmetries.` : `There are ${s.turns} symmetries, and none turns the brooch over.`}
          </p>
        </div>
      </div>
    </>
  );
}
