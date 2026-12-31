"use client";

import { useState } from "react";
import { view } from "../geo-helly/field";
import { dec } from "../numbers";
import { Dial, Sheet } from "./parts";
import { oval, type P } from "./table";

const v = view(18, [2.6, 0]);

/** Points spaced equally round a circle with the radius 8 are folded onto a mark, on a larger sheet of paper. */
export default function OwnFolds() {
  const [d, place] = useState(5.3);
  const [n, fold] = useState(5);
  const creases = Array.from({ length: n }, (_, i) => {
    const s = ((2 * i + 1) * Math.PI) / n;
    const g: P = [8 * Math.cos(s), 8 * Math.sin(s)];
    return v.line([g[0] - d, g[1]], (64 - d * d) / 2);
  });
  return (
    <>
      <Dial id="mark" label={`The mark is ${dec(d, 1)} from the centre`} value={d} min={0} max={12} step={0.1} on={place} says={dec(d, 1)} />
      <Dial id="folds" label={`${n} ${n === 1 ? "fold" : "folds"}`} value={n} min={1} max={72} on={fold} />
      <div className="duo duo--even">
        <Sheet says={`A circle with the radius 8, and ${n} ${n === 1 ? "crease line" : "crease lines"} on the larger sheet around it`}>
          <path className="body" d={v.d(oval(8, 8))} />
          {creases.map((c, i) => (
            <path key={i} className="crease" d={c} />
          ))}
          <path className="track track--soft" d={v.d(oval(8, 8))} />
          <circle className="crumb" cx={v.x([0, 0])} cy={v.y([0, 0])} r={4} />
          <circle className="tick" cx={v.x([d, 0])} cy={v.y([d, 0])} r={6} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p className="big">{n === 1 ? "One crease." : `${n} creases.`}</p>
          <p>
            {n < 12
              ? "The points of the edge that are folded onto the mark are spaced equally round the circle. A new number of folds takes new points. Take more folds."
              : d < 7.95
                ? `No crease enters the ellipse that is 8 long and ${d === 0 ? "" : "about "}${dec(Math.sqrt(64 - d * d), 1)} wide. All possible creases together leave just its inside free.`
                : d < 8.05
                  ? "The mark lies on the edge. All creases pass through the centre."
                  : "The mark lies beside the disc. All possible creases together leave two regions free, one around the centre and one around the mark."}
          </p>
        </div>
      </div>
    </>
  );
}
