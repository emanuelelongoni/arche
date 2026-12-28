"use client";

import { Choose, Scrub, kept } from "../kit";
import { q, strings, type Pt } from "./exact";
import { Dot, Line, Name, Path, Plane, Point, Pull, Rat, outside, type View } from "./plane";

type Posts = { a: Pt; b: Pt; a2: Pt; b2: Pt };
const own = kept<Posts & { t: number }>({ a: [1, 2], b: [4, 1], a2: [2, 7], b2: [6, 8], t: 4 });
const GIVEN: (Posts & { name: string })[] = [
  { name: "two fences", a: [1, 2], b: [4, 1], a2: [2, 7], b2: [6, 8] },
  { name: "two strings parallel", a: [1, 3], b: [4, 2], a2: [2, 6], b2: [6, 8] },
  { name: "a common post", a: [1, 5], b: [4, 3], a2: [1, 5], b2: [4, 7] },
];
const VIEW: View = { x0: -1, y0: -1.2, w: 13, h: 11.5, u: 36 };

/** Two fences with a third post at the same ratio in each: what the three strings do. */
export default function Strings() {
  const { a, b, a2, b2, t } = own.use();
  const T = q(t, 2);
  const s = strings(a, b, a2, b2, T);
  const third = (p: Pt, r: Pt): Pt => [p[0] + (t / 2) * (r[0] - p[0]), p[1] + (t / 2) * (r[1] - p[1])];
  const [c, c2] = [third(a, b), third(a2, b2)];
  const no = [
    [a, b],
    [a2, b2],
  ].findIndex(([p, r]) => String(p) === String(r));
  const zero = s.none.findIndex(Boolean);
  const NAMES = ["first", "second", "third"];
  return (
    <>
      <p>
        Pull the first and the second post of each fence. The third stands in both fences at the ratio <i>t</i> = <Scrub value={t} min={-2} max={6} px={22} label="The ratio" show={(v) => <Rat v={q(v, 2)} />} on={(t) => own.set({ t })} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.a, g.b, g.a2, g.b2]) === String([a, b, a2, b2]))} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b, a2: GIVEN[i].a2, b2: GIVEN[i].b2 })} label="Fences to begin with" />
      <div className="duo">
        <Plane
          view={VIEW}
          label="Two fences with three posts each, and the strings between them"
          over={(svg) => (
            <>
              <Pull svg={svg} view={VIEW} p={a} label="The first post, A" on={(a) => own.set({ a })} />
              <Pull svg={svg} view={VIEW} p={b} label="The second post, B" on={(b) => own.set({ b })} />
              <Pull svg={svg} view={VIEW} p={a2} kind="b" label="The first post of the other fence, A′" on={(a2) => own.set({ a2 })} />
              <Pull svg={svg} view={VIEW} p={b2} kind="b" label="The second post of the other fence, B′" on={(b2) => own.set({ b2 })} />
            </>
          )}
        >
          <Line view={VIEW} a={a} b={b} is="pale" />
          <Line view={VIEW} a={a2} b={b2} is="pale" />
          {[[a, a2], [b, b2], [c, c2]].map(([p, r], i) => (
            <Path key={i} view={VIEW} p={[p, r]} is={i === 2 ? "other" : undefined} />
          ))}
          <Dot view={VIEW} p={c} />
          <Dot view={VIEW} p={c2} />
          {[a, b, c].map((p, i) => (
            <Name key={i} view={VIEW} p={p} dy={27} dx={i === 2 && s.repeated !== null ? 34 : 0}>
              {"ABC"[i]}
            </Name>
          ))}
          {[a2, b2, c2].map((p, i) => (
            <Name key={i} view={VIEW} p={p} dy={-15} dx={i === 2 && s.repeated !== null ? 34 : 3}>
              {"ABC"[i]}′
            </Name>
          ))}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17.5em" } as React.CSSProperties}>
          {no >= 0 ? (
            <>
              <p className="big">Two posts stand at one place.</p>
              <p>Then their shift is 0, and nothing has a ratio to it. Pull them apart.</p>
            </>
          ) : (
            <>
              <p className="big">{s.parallel ? (zero >= 0 ? "The other strings are parallel." : "All three strings are parallel.") : "No two strings are parallel."}</p>
              <p>
                The strings are the shifts <Point x={<Rat v={s.strings[0][0]} />} y={<Rat v={s.strings[0][1]} />} />, <Point x={<Rat v={s.strings[1][0]} />} y={<Rat v={s.strings[1][1]} />} /> and <Point x={<Rat v={s.strings[2][0]} />} y={<Rat v={s.strings[2][1]} />} />.
              </p>
              <p>
                {s.repeated !== null
                  ? `With this ratio the third string is the ${NAMES[s.repeated]} once more. So here it tells nothing new.`
                  : zero >= 0
                    ? `The ${NAMES[zero]} string is the shift 0, for the two fences have this post in common. The shift 0 is a multiple of every shift, and so this is the missing condition.`
                    : s.parallel
                      ? "The first two are multiples of one shift, and so the third is one too. Change t: it stays so."
                      : "In both fences the ratio is the same, and it does not help. If the first two were parallel, the third would be too."}{" "}
                {outside(VIEW, [{ name: "C", p: c }, { name: "C′", p: c2 }])}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
