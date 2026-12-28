"use client";

import { Fragment } from "react";
import { Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { lowest, mul, num, q, type Q } from "../geo-affine/exact";
import { Path, Plane, Pull, Rat, type View } from "../geo-affine/plane";
import { factors, horizon, photo, post, seen } from "./picture";
import "../nt-division/division.css";
import "./infinity.css";

const own = kept({ one: 18, two: 30, car: 50, zero: 10, unit: 4 });
const VIEW: View = { x0: -12, y0: -10, w: 124, h: 52, u: 6 };
const STEP = 8;

/** A photograph of a road with posts at equal distances: the reader pulls the posts 1 and 2 and the car, and reads off the road (`posts`), or measures the four points with a ruler of any unit (`ruler`). */
export default function Road({ show = "posts" }: { show?: "posts" | "ruler" }) {
  const { one, two, car, zero, unit } = own.use();
  const f = photo(one, two);
  const end = horizon(f);
  const s = post(f, car);
  const [d, al, ga] = lowest([q(f.delta), q(f.alpha), q(f.gamma)]);
  const high = (n: number) => (24 * f.alpha) / (f.alpha + f.gamma * n);
  const posts = Array.from({ length: 41 }, (_, i) => i - 6).flatMap((n) => {
    const x = seen(f, n);
    return x === null || x < -12 || x > 112 ? [] : [{ n, x, h: high(n) }];
  });
  // where the posts stand too close to be drawn, a strip
  const last = f.gamma > 0 ? posts[posts.length - 1] : posts[0];
  const rest: [number, number][] | null = end && last && (f.gamma > 0 || last.n === -6) ? [[last.x, 0], [last.x, last.h], [num(end), 0]] : null;
  const at = (x: Q) => q((x.n - BigInt(zero) * x.d) , x.d * BigInt(unit));
  const known = s && s !== "end" ? s : null;
  const two4 = known && known.n !== 0n ? factors(end, q(0), q(one), q(car)) : null;
  return (
    <>
      <p>
        {show === "posts" ? (
          "Another road, also with a post every 50 metres. Pull the posts 1 and 2 in the photograph, and pull the car."
        ) : (
          <>
            The same road. Lay the ruler with its zero at <Scrub value={zero} min={-20} max={60} label="The zero of the ruler" on={(zero) => own.set({ zero })} /> millimetres, and let its unit have <Scrub value={unit} min={1} max={12} label="The unit of the ruler" on={(unit) => own.set({ unit })} /> millimetres.
          </>
        )}
      </p>
      <Plane
        view={VIEW}
        grid={false}
        square={false}
        label="The photograph of the road, with its posts, the car and the horizon"
        over={(svg) => (
          <>
            <Pull svg={svg} view={VIEW} p={[one, 0]} min={4} max={two - 1} label="The post 1" says={`${one} millimetres`} on={([x]) => own.set({ one: clamp(x, 4, two - 1) })} />
            <Pull svg={svg} view={VIEW} p={[two, 0]} min={one + 1} max={90} label="The post 2" says={`${two} millimetres`} on={([x]) => own.set({ two: clamp(x, one + 1, 90) })} />
            <Pull svg={svg} view={VIEW} p={[car, -5]} kind="b" label="The car" says={`${car} millimetres`} on={([x]) => own.set({ car: x })} />
          </>
        )}
      >
        <Path view={VIEW} is="goal" p={[[-12, 0], [end && num(end) > 0 ? num(end) : 112, 0]]} />
        {posts.map((p) => (
          <Path key={p.n} view={VIEW} p={[[p.x, 0], [p.x, p.h]]} is={p.n < 0 ? "pale" : undefined} />
        ))}
        {rest && <Path view={VIEW} fill p={rest} />}
        {end && num(end) > -12 && num(end) < 112 && <Path view={VIEW} is="dash" p={[[num(end), -10], [num(end), 42]]} />}
        {posts.filter((p, i, all) => p.n >= 0 && (!i || p.n < 3 || p.x - all[i - 1].x > 4.5)).map((p) => (
          <text key={p.n} className="lab" x={(p.x + 12) * 6} y={Math.max(16, (42 - p.h - 2) * 6)} textAnchor="middle">
            {p.n}
          </text>
        ))}
      </Plane>
      {show === "posts" ? (
        <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            {s === "end" ? (
              "Nothing on the road is seen here."
            ) : !s ? (
              "There is no road here."
            ) : (
              <>
                The car is {s.d === 1n ? "at" : "at the number"} {s.d === 1n && "the post "}
                <Rat v={s} />.
              </>
            )}
          </p>
          <p>
            {s === "end" ? (
              "The road comes as near to this place as one likes. This is the picture of its point at infinity."
            ) : !s ? (
              "What lies beyond the end of the road in the picture belongs to no point of the road in front of the camera."
            ) : (
              <>
                This is <Rat v={mul(s, q(50))} /> metres from the post 0{s.n < 0n && ", counted backwards"}.
              </>
            )}
          </p>
          <p>
            The post <i>s</i> is seen at <span style={{ whiteSpace: "nowrap" }}><i>x</i> = {d}<i>s</i> : ({al} {ga < 0 ? "−" : "+"} {Math.abs(ga) === 1 ? "" : Math.abs(ga)}<i>s</i>)</span>.{" "}
            {end ? (
              <>
                The road ends at <Rat v={end} /> millimetres{ga < 0 ? ", and it is the end on the other side, for this road comes towards the camera." : "."}
              </>
            ) : (
              "Here the road is parallel to its picture. All ratios are kept, and the road has no end in the picture."
            )}
          </p>
        </div>
      ) : (
        <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "11.5em" } as React.CSSProperties}>
          <div className="geo-four">
            {([["the end of the road, A", end], ["the post 0, B", q(0)], ["the post 1, C", q(one)], ["the car, D", q(car)]] as [string, Q | null][]).map(([name, x]) => (
              <Fragment key={name}>
                <span>{name}</span>
                <b>{x ? <Rat v={at(x)} /> : "at infinity"}</b>
              </Fragment>
            ))}
          </div>
          {two4 && known ? (
            <p>
              The ratio of C and D from B is <Rat v={two4[0]} />, {end ? <>and A corrects it by the factor <Rat v={two4[1]} />. The product is <Rat v={known} />,</> : "and as A is at infinity, nothing is corrected. This is"} the number of the car on the road. Move the ruler: the four numbers change, and this one does not.
            </p>
          ) : known ? (
            <p>The car is at the post 0. So D = B, and the cross ratio is 0.</p>
          ) : (
            <p>The car is not on the road. Pull it back.</p>
          )}
        </div>
      )}
    </>
  );
}
