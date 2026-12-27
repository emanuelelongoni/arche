"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { layers, onFold, strip, type Point } from "./cloth";
import "./own-cloth.css";

const TABLE = 300;
const [LEFT, RIGHT] = [60, 440];
const GIVEN: { name: string; line: Point[] }[] = [
  { name: "two folds", line: [[LEFT, TABLE], [250, 270], [330, 220], [190, 160], [270, 80], [RIGHT, TABLE]] },
  { name: "four folds", line: [[LEFT, TABLE], [330, 270], [130, 210], [350, 160], [170, 100], [RIGHT, TABLE]] },
  { name: "torn off on the right", line: [[LEFT, TABLE], [250, 260], [370, 200], [300, 110], [190, 120], [110, 190]] },
];

/** A strip of cloth from the side, which the reader pulls into folds, and a needle: the layers with their signs, and their sum. */
export default function OwnCloth() {
  const svg = useRef<SVGSVGElement>(null);
  const [line, set] = useState(GIVEN[0].line);
  const [p, stand] = useState(228);
  const drawn = strip(line);
  const hit = layers(drawn, p);
  const fold = onFold(drawn, p, 2.5);
  const sum = hit.reduce((s, h) => s + h.sign, 0);
  const [begin, end] = [line[0][0], line.at(-1)![0]];
  const rim = Math.abs(end - p) < 1;
  const torn = end !== RIGHT || line.at(-1)![1] !== TABLE;
  const put = (i: number, x: number, y: number) => set(line.map((q, j) => (j === i ? [clamp(Math.round(x), 20, 480), clamp(Math.round(y), 30, TABLE)] : q)));
  const move = (x: number) => stand(clamp(Math.round(x), LEFT + 6, RIGHT - 6));
  const ups = hit.filter((h) => h.sign > 0).length;
  return (
    <>
      <p>A strip of cloth from the side. Pull it into folds by its dots, and move the needle. Or begin with a cloth</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.line.join() === line.join())} on={(i) => set(GIVEN[i].line)} label="A cloth to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 500 350" className="art cloth" role="group" aria-label={`A strip of cloth and a needle that goes through ${hit.length} layers.`}>
          <path className="tabletop" d={`M20 ${TABLE + 7}H480`} />
          <path className="needle" d={`M${p} 14V${TABLE + 22}`} />
          <path className="strip" d={`M${drawn.map((q) => q.join(" ")).join("L")}`} />
          <circle className="pin" cx={LEFT} cy={TABLE} r={7} />
          {!torn && <circle className="pin" cx={RIGHT} cy={TABLE} r={7} />}
          {hit.map((h, i) => (
            <g key={i}>
              <circle className="hit-at" cx={p} cy={h.y} r={4} />
              <circle className="lay" data-back={h.sign < 0 || undefined} cx={p - 26} cy={h.y - 16} r={11} />
              <text x={p - 26} y={h.y - 10}>
                {h.sign > 0 ? "+" : "−"}
              </text>
            </g>
          ))}
          {line.map(([x, y], i) =>
            i === 0 || (i === line.length - 1 && !torn) ? null : (
              <Grip key={i} svg={svg} x={x} y={y} now={x} min={20} max={480} says={`${x} to the right, ${TABLE - y} up`} kind="a" label={i === line.length - 1 ? "The loose end" : `Dot ${i} of the cloth`} move={(a, b) => put(i, a, b)} nudge={(d, upright) => (upright ? put(i, x, y - 8 * d) : put(i, x + 8 * d, y))} />
            ),
          )}
          <Grip svg={svg} x={p} y={16} now={p} min={LEFT + 6} max={RIGHT - 6} kind="b" label="The needle" move={(x) => move(x)} nudge={(d) => move(p + 5 * d)} />
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            {fold || rim ? (
              <>
                <p className="big">{rim ? "The needle meets the loose end." : "The needle runs along a fold."}</p>
                <p>{rim ? "Here the count has no meaning. On the other side of the end the sum will be another one." : "Here a layer has the slope 0, and it gets no sign. A little to one side there are two layers more than on the other, and they have opposite signs."}</p>
              </>
            ) : (
              <>
                <p className="big">
                  {hit.length === 1 ? "One layer" : hit.length ? `${hit.length} layers` : "No layer"}, with the sum {signed(sum)}.
                </p>
                <p>{hit.length ? `Along the strip the signs are ${hit.map((h) => (h.sign > 0 ? "+" : "−")).join(" ")}. ${ups} run to the right and ${hit.length - ups} back.` : "The strip turns back before it reaches the needle."}</p>
                <p>
                  {(begin < p) === (end < p)
                    ? "Both ends lie on the same side of the needle. So one comes back as often as one goes, and the sum is 0 for every cloth with these ends."
                    : "The ends lie on different sides of the needle. So the sum is 1 for every cloth with these ends."}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
