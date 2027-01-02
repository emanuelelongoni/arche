"use client";

import { kept } from "../kit";
import { q, type Pt } from "../geo-affine/exact";
import { Line, Name, Path, Plane, Pull, Rat, type View } from "../geo-affine/plane";
import { weights } from "./convex";
import "./between.css";

const T: Pt[] = [[5, 8], [3, 3], [9, 4]];
const VIEW: View = { x0: 0, y0: 0, w: 12, h: 11, u: 40 };
const start: Pt = [5, 5];
const key = (p: Pt) => weights(T, p).w.map((x) => (x > 0 ? "+" : x < 0 ? "−" : "0")).join(" ");
const own = kept<{ p: Pt; seen: string[] }>({ p: start, seen: [key(start)] });
const ALL = ["+ + +", "− + +", "+ − +", "+ + −", "+ − −", "− + −", "− − +", "− − −"];
const HELP: Record<string, string> = {
  "+ + +": "You are inside the triangle.",
  "− + +": "You are behind the side BC.",
  "+ − +": "You are behind the side CA.",
  "+ + −": "You are behind the side AB.",
  "+ − −": "You are behind the corner A.",
  "− + −": "You are behind the corner B.",
  "− − +": "You are behind the corner C.",
};

/** A point to pull through the countries between three rivers: its three weights, and the list of the signs that were met. */
export default function Countries() {
  const { p, seen } = own.use();
  const { w, of } = weights(T, p);
  const now = key(p);
  const put = (p: Pt) => {
    const k = key(p);
    own.set({ p, seen: k.includes("0") || seen.includes(k) ? seen : [...seen, k] });
  };
  return (
    <>
      <p>Pull the point into one country after the other.</p>
      <div className="duo">
        <Plane view={VIEW} label="The three lines through the sides of a triangle, and a point" over={(svg) => <Pull svg={svg} view={VIEW} p={p} kind="b" label="The point" says={now} on={put} />}>
          <Path view={VIEW} p={T} fill />
          {T.map((a, i) => (
            <Line key={i} view={VIEW} a={a} b={T[(i + 1) % 3]} />
          ))}
          {T.map((a, i) => (
            <Name key={i} view={VIEW} p={a} dx={[24, -24, 6][i]} dy={[-2, 2, 30][i]}>
              {"ABC"[i]}
            </Name>
          ))}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">{HELP[now] ?? "You are in a river."}</p>
          <p>
            The weights of A, B and C are <Rat v={q(w[0], of)} />, <Rat v={q(w[1], of)} /> and <Rat v={q(w[2], of)} />. {now.includes("0") ? "A weight that is 0 belongs to neither bank." : "Their sum is 1."}
          </p>
          <div className="geo-signs">
            {ALL.map((k) => (
              <span key={k} data-on={seen.includes(k) || undefined} data-now={k === now || undefined}>
                {k}
              </span>
            ))}
          </div>
          <p>{seen.length < 7 ? `You have been in ${seen.length} ${seen.length === 1 ? "country" : "countries"}.` : "You have been in all seven. The eighth list is not there: three negative numbers do not have the sum 1."}</p>
        </div>
      </div>
    </>
  );
}
