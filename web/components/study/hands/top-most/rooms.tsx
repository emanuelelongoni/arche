"use client";

import { useMemo, useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { Act, Said, round } from "../ana-shared/plot";
import { pieces, room, type P } from "./thin";

const [C, ONE, LAST] = [230, 205, 24];
const FIRST = { c: [0.02, 0.4] as P, r: 45 };
const BILLIONS = 1e12;
/** 1234567 as "1.2 million". */
const times = (v: number) => (v < 1e6 ? Math.round(v).toLocaleString("en-US") : v < 1e9 ? `${(v / 1e6).toFixed(1)} million` : v < BILLIONS * (1 - 1e-9) ? `${(v / 1e9).toFixed(1)} billion` : v < BILLIONS * (1 + 1e-9) ? "a thousand billion" : "more than a thousand billion");

/** Discs inside discs, each off one more thin set. The set always goes through the middle of the disc that the reader has chosen. */
export default function Rooms() {
  const [n, setN] = useState(0);
  const [small, setSmall] = useState(1);
  const [{ c, r }, setDisc] = useState(FIRST);
  const svg = useRef<SVGSVGElement>(null);
  const thin = useMemo(() => pieces(n), [n]);
  const now = room(n, c, r / 100);
  const move = (x: number, y: number) => {
    const d = Math.max(1, Math.hypot(x, y) / 0.97);
    setDisc({ c: [Math.round((x / d) * 100) / 100, Math.round((y / d) * 100) / 100], r });
  };
  const keep = () => {
    setSmall((small * 100) / r);
    setN(n + 1);
    setDisc({ c: [0, 0], r: 30 });
  };
  const again = () => {
    setN(0);
    setSmall(1);
    setDisc(FIRST);
  };
  return (
    <>
      <p>
        Pull the small disc off the dark set, and make it small enough. Its radius is <Scrub value={r} min={1} max={95} px={4} label="The radius of your disc in hundredths of the large one" on={(v) => setDisc({ c, r: v })} /> hundredths of the large one.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`A disc, the ${n + 1}. thin set in it, and your smaller disc`}>
          <circle className="rl-field" cx={C} cy={C} r={ONE} />
          <clipPath id="tm-disc">
            <circle cx={C} cy={C} r={ONE} />
          </clipPath>
          <g clipPath="url(#tm-disc)">
            {thin.lines.map((l, i) => (l.length === 1 ? <circle key={i} className="rl-dot--ink" cx={round(C + ONE * l[0][0])} cy={round(C - ONE * l[0][1])} r={thin.dust ? 4.5 : 2} /> : <path key={i} className="rl-a" d={"M" + l.map(([x, y]) => `${round(C + ONE * x)} ${round(C - ONE * y)}`).join("L")} />))}
          </g>
          <circle className="rl-thin" cx={C} cy={C} r={ONE} />
          <circle className="rl-wash--b" cx={C + ONE * c[0]} cy={C - ONE * c[1]} r={(ONE * r) / 100} />
          <circle className="rl-b" cx={C + ONE * c[0]} cy={C - ONE * c[1]} r={(ONE * r) / 100} />
          <Grip svg={svg} x={C + ONE * c[0]} y={C - ONE * c[1]} now={Math.round(c[0] * 100)} min={-97} max={97} says={`${Math.round(c[0] * 100)} hundredths to the right and ${Math.round(c[1] * 100)} up`} kind="b" label="The centre of your disc" move={(x, y) => move((x - C) / ONE, (C - y) / ONE)} nudge={(d, up) => move(clamp(c[0] + (up ? 0 : d * 0.03), -1, 1), clamp(c[1] + (up ? d * 0.03 : 0), -1, 1))} />
        </svg>
        <Said tall="15em">
          <p className="big">{now === "free" ? `This disc is off set number ${n + 1}.` : now === "met" ? `This disc still meets set number ${n + 1}.` : "This disc does not lie inside the large one."}</p>
          <p>
            {now === "free"
              ? n < LAST ? "Keep it, and you will never leave it again. Then the next set comes." : "And so on, for ever."
              : now === "met"
                ? "Pull it away from the set, or make it smaller. There is always a place, since the set is closed and has no room in it."
                : "Pull it towards the middle, or make it smaller."}
          </p>
          <p>{n === 0 ? "Nothing has been decided yet." : `Whatever happens from now on, your point is off the first ${n === 1 ? "set" : `${n} sets`}. The large disc of this picture is ${small < BILLIONS * (1 + 1e-9) ? `about ${times(small)}` : times(small)} times smaller than the first one.`}</p>
          <p className="hands__acts">
            <Act on={keep} off={now !== "free" || n >= LAST}>
              Keep this disc
            </Act>
            {n > 0 && <Act on={again}>Begin again</Act>}
          </p>
        </Said>
      </div>
      <p className="lab">After each step the picture shows only the disc that you kept, enlarged. A curved set is here a chain of short straight pieces, and a thick dot stands for the point in its middle.</p>
    </>
  );
}
