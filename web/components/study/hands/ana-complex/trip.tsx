"use client";

import { dec } from "../numbers";
import { area, turns } from "./loops";
import { CX, CY, Plane, Said } from "./plane";
import { Begin, Corners, Line, ways } from "./way";

const own = ways(0);
const times = (n: number, unit: string) => (n === 0 ? "0" : `${n === 1 ? "" : n === -1 ? "−" : `${dec(n, Number.isInteger(n) ? 0 : 2)} · `}${unit}`);

/** A round trip with six corners, and what it costs for three functions. */
export default function Trip() {
  const { w } = own.use();
  const set = (v: typeof w) => own.set({ w: v });
  const [S, n] = [area(w), turns(w, [0, 0])];
  return (
    <>
      <p>Pull the corners of the way. The dark point is 0. Or begin with a way</p>
      <Begin w={w} set={set} />
      <div className="duo">
        <Plane label="A closed way with six corners, and the point 0">
          {(svg) => (
            <>
              <Line w={w} />
              <circle className="pl-post" cx={CX} cy={CY} r={6} />
              <Corners svg={svg} w={w} set={set} />
            </>
          )}
        </Plane>
        <Said tall="17em">
          <p>Once along this way, in the direction of the arrows, one adds up</p>
          <dl className="pl-list">
            <dt>
              for z<sup>2</sup>
            </dt>
            <dd>0</dd>
            <dt>for z̄</dt>
            <dd>
              {S === 0 ? "0" : `2i · ${S < 0 ? `(${dec(S, 2)})` : dec(S, 2)}`}
            </dd>
            <dt>
              for <sup>1</sup>⁄<sub>z</sub>
            </dt>
            <dd>{n === null ? "nothing, the way runs through 0" : times(n, "2πi")}</dd>
          </dl>
          <p className="big">{n === null ? "At 0 the function 1/z has no value." : n === 0 ? "The hole costs nothing here." : `The hole costs ${Math.abs(n) === 1 ? "one full turn" : `${Math.abs(n)} full turns`}${n < 0 ? ", clockwise" : ""}.`}</p>
          <p>
            {S === 0 ? "The conjugate costs nothing either: the area has a sign, and here the two parts cancel. That does not give it an antiderivative." : S < 0 ? "The area counts as negative where one goes round it clockwise." : "Pull a corner a little. The price for the conjugate changes with the area. The price for 1/z does not, until the way runs over 0."}
          </p>
        </Said>
      </div>
    </>
  );
}
