"use client";

import { useRef, useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { Triple } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2, to } from "../lin-shared/sheet";
import "./invariant.css";

const S = 40;
const GIVEN = [
  { name: "the deck of cards", m: [1, 1, 1] },
  { name: "different factors", m: [1, 1, 2] },
  { name: "nothing slides", m: [2, 0, 2] },
  { name: "it falls onto U", m: [2, 1, 0] },
];

/** A map that keeps the horizontal line U, given by a, c and d. The reader pulls a second line and looks for a partner of U. */
export default function OwnPartner() {
  const svg = useRef<SVGSVGElement>(null);
  const [m, set] = useState(GIVEN[0].m);
  const [w, pull] = useState<P2>([1, 2]);
  const [a, c, d] = m;
  const t: P2 = [a * w[0] + c * w[1], d * w[1]];
  const kept = t[0] === d * w[0];
  const entry = (i: number, name: string) => <Scrub value={m[i]} min={-3} max={3} px={20} label={name} on={(v) => set(m.map((o, k) => (k === i ? v : o)))} />;
  const long = 14 / (Math.hypot(...w) || 1);
  return (
    <>
      <p>Pull at the three numbers, and at <i>w</i>. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m.join() === m.join())} on={(i) => set(GIVEN[i].m)} label="A map to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label="The line U, a second line, and the image of w">
          <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
            <path d={`M${to([-9, 0], S)}L${to([9, 0], S)}`} className="line-u" />
            <path d={`M${to([-w[0] * long, -w[1] * long], S)}L${to([w[0] * long, w[1] * long], S)}`} className="kept-line" />
            <Arrow v={t} s={S} kind="b" />
          </svg>
          <text x={18} y={200} className="cap">
            U
          </text>
          <Arrow v={w} s={S} kind="a" />
          <Name v={w} s={S}>
            w
          </Name>
          <Tip svg={svg} v={w} s={S} kind="a" name="The vector w" on={pull} />
        </Sheet>
        <div>
          <p>
            <span className="tab tab--own" style={{ "--cols": 2 } as React.CSSProperties}>
              <span>{entry(0, "Inside U")}</span>
              <span>{entry(1, "How far the parallels slide")}</span>
              <span>0</span>
              <span>{entry(2, "Among the parallels")}</span>
            </span>
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p className="big">{!w[1] ? "This w lies in U." : kept ? "Here is a partner of U." : "This line is not kept."}</p>
            <p>
              <i>w</i> = <Triple v={w} /> goes to <Triple v={t} />
              {!w[1] ? ". A partner needs a vector outside of U." : kept ? `, and this is ${signed(d)} times w. In the basis (1, 0), w the map is diagonal, with ${signed(a)} and ${signed(d)}.` : ", and this is no multiple of w."}
            </p>
            <p>
              {a !== d
                ? `The two parts have the different factors ${signed(a)} and ${signed(d)}. So there is exactly one partner, the line of (${signed(c)}, ${signed(d - a)}).`
                : c
                  ? `Both parts have the factor ${signed(a)}, and the parallels slide. No line can be a partner.`
                  : `The map multiplies everything by ${signed(a)}. Every other line is a partner.`}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
