"use client";

import { useRef, useState } from "react";
import { q } from "../lin-shared/exact";
import { Triple, Vector } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2, to } from "../lin-shared/sheet";
import { Exact } from "../lin-shared/written";
import "../lin-invariant/invariant.css";

const S = 42;

/** The projection onto the line of u along the line of k, both of the reader's choice, with a vector v. */
export default function OwnProjection() {
  const svg = useRef<SVGSVGElement>(null);
  const [u, image] = useState<P2>([3, 1]);
  const [k, kernel] = useState<P2>([1, 2]);
  const [v, pull] = useState<P2>([-1, 3]);
  const D = u[0] * k[1] - u[1] * k[0];
  const P = D ? [[q(u[0] * k[1], D), q(-u[0] * k[0], D)], [q(u[1] * k[1], D), q(-u[1] * k[0], D)]] : null;
  const c = D ? (v[0] * k[1] - v[1] * k[0]) / D : 0;
  const pv: P2 = [c * u[0] || 0, c * u[1] || 0];
  const exact = [q((v[0] * k[1] - v[1] * k[0]) * u[0], D || 1), q((v[0] * k[1] - v[1] * k[0]) * u[1], D || 1)];
  const all = (w: P2) => {
    const l = 14 / (Math.hypot(...w) || 1);
    return `M${to([-w[0] * l, -w[1] * l], S)}L${to([w[0] * l, w[1] * l], S)}`;
  };
  const same = D !== 0 && pv[0] === v[0] && pv[1] === v[1];
  return (
    <div className="duo">
      <Sheet svg={svg} s={S} label="The image, the kernel, and a vector with its shadow">
        <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
          <path d={all(u)} className="line-u" />
          <path d={all(k)} className="kept-line" />
          {D !== 0 && <path d={`M${to(v, S)}L${to(pv, S)}`} className="guide" />}
          {D !== 0 && <Arrow v={pv} s={S} kind="b" />}
        </svg>
        <Arrow v={v} s={S} kind="a" />
        <Name v={v} s={S}>
          v
        </Name>
        <Name v={u} s={S}>
          u
        </Name>
        <Name v={k} s={S}>
          k
        </Name>
        <Tip svg={svg} v={u} s={S} kind="b" name="The image, by u" on={image} />
        <Tip svg={svg} v={k} s={S} kind="b" name="The kernel, by k" on={kernel} />
        <Tip svg={svg} v={v} s={S} kind="a" name="The vector v" on={pull} />
      </Sheet>
      <div>
        <p>
          Choose the image by <i>u</i> and the kernel by <i>k</i>. Then pull at <i>v</i>.
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {P ? (
            <>
              <p className="product">
                <i>P</i> = <Exact of={P} />
              </p>
              <p>
                <i>P</i> sends <Triple v={v} /> to <Vector v={exact} />
                {same ? ", and so it changes nothing here: v lies in the image." : !pv[0] && !pv[1] ? ": this v lies in the kernel." : ". The second time nothing more happens."}
              </p>
              <p>The two numbers on the diagonal add up to 1, the dimension of the image, whichever two lines you take.</p>
            </>
          ) : (
            <>
              <p className="big">There is no such projection.</p>
              <p>{(!u[0] && !u[1]) || (!k[0] && !k[1]) ? "One of the two vectors is 0 and gives no line." : "The two lines are the same. Together they do not give the plane, and a vector outside cannot be taken apart."}</p>
            </>
          )}
        </div>
      </div>
    </div>
  );
}
