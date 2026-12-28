"use client";

import { Choose, kept, signed } from "../kit";
import { NAMES, STEPS, FIRST, HALF, basic, borderOfPart, crossing, inA, inside, onTyre, places, town, type Place } from "./net";
import { FIELDS, PLACES, Tyre, onMap, press, road, shape, spot } from "./tyre";

const GIVEN = [
  { name: "far away and home", start: 2, steps: [0, 2, 1, 0] },
  { name: "around two fields", start: 2, steps: [0, 2, 3, 5] },
  { name: "not home yet", start: 2, steps: [1, 0] },
];
/** The reader's own trip on the tyre: the town where it begins, and its steps. */
const own = kept({ start: GIVEN[0].start, steps: GIVEN[0].steps });
const pair = ([a, b]: Place) => `(${signed(a)}, ${signed(b)})`;
const inBasis = (p: Place) =>
  basic(p)
    .map((n, i) => ({ n, v: ["(2, −1)", "(1, 3)"][i] }))
    .filter(({ n }) => n)
    .map(({ n, v }, i) => `${i ? (n < 0 ? " − " : " + ") : n < 0 ? "−" : ""}${Math.abs(n) === 1 ? "" : `${Math.abs(n)} · `}${v}`)
    .join("");
const and = (all: string[]) => (all.length < 2 ? all.join("") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);

/** The reader's own trip on the unrolled tyre. `sum`: its steps are added up. `cut`: it is cut into its parts in the two tubes. */
export default function OwnTrip({ show = "sum" }: { show?: "sum" | "cut" }) {
  const { start, steps } = own.use();
  const line = places(steps);
  const here = line.at(-1)!;
  const [begin, at] = [town(start, [0, 0]), town(start, here)];
  const home = begin === at;
  const zero = !here[0] && !here[1];
  const full = home && zero ? inside(steps) : [];
  const many = full.reduce((s, [, n]) => s + Math.abs(n), 0);
  const next = (s: number): Place => [here[0] + STEPS[s][0], here[1] + STEPS[s][1]];
  const may = (s: number) => steps.length < 24 && onMap(next(s));
  const go = (s: number) => may(s) && own.set({ steps: [...steps, s] });
  const parts = inA(start, steps);
  const ends = borderOfPart(start, steps);
  const k = crossing(ends);
  const points = (ring: boolean) => and(ends.flatMap((n, t) => (n && FIRST.has(t) === ring ? [`${n < 0 ? "−" : "+"}${Math.abs(n) > 1 ? Math.abs(n) : ""}[${t}]`] : [])));
  const cut = show === "cut";
  return (
    <>
      <p>
        {cut
          ? "This is the unrolled tyre with seven towns, cut into two tubes. A is shaded and B is light. They share the ring 0, 1, 2 and the ring 3, 6, 4, 5. The trip is yours: touch a neighbouring town, or use the buttons. Or begin with a trip"
          : "Now travel yourself. Touch a neighbouring town, or use the buttons. Or begin with a trip"}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.start === start && g.steps.join() === steps.join())} on={(i) => own.set({ start: GIVEN[i].start, steps: GIVEN[i].steps })} label="A trip to begin with" />
      <div className="duo">
        <Tyre
          start={start}
          label={`The unrolled map. You began in town ${begin} and are in town ${at}.`}
          land={
            cut
              ? FIELDS.filter((f) => HALF.has(onTyre(start, f))).map((f) => <path key={f.join()} className="land" d={shape(f)} />)
              : full.map(([f, n]) => <path key={f.join()} className="full" data-more={Math.abs(n) > 1 || undefined} d={shape(f)} />)
          }
        >
          {PLACES.filter((p) => town(start, p) === begin).map((p) => (
            <circle key={p.join()} className="home" cx={spot(p)[0]} cy={spot(p)[1]} r={16} />
          ))}
          {steps.map((_, i) => (
            <path key={i} className="step" data-part={cut && !parts[i] ? "b" : undefined} d={road(line[i], line[i + 1])} />
          ))}
          {STEPS.map((_, s) => {
            if (!may(s)) return null;
            const [x, y] = spot(next(s));
            return (
              <g key={s} {...press(() => go(s))} aria-label={`To town ${town(start, next(s))}`}>
                <circle className="touch" cx={x} cy={y} r={27} />
              </g>
            );
          })}
          <circle className="here" cx={spot(here)[0]} cy={spot(here)[1]} r={15} />
          <text x={spot(here)[0]} y={spot(here)[1] + 6.5}>
            {at}
          </text>
        </Tyre>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": cut ? "17em" : "13em" } as React.CSSProperties}>
            <p className="lab">{line.map((p) => town(start, p)).join(" → ")}</p>
            {!home ? (
              <>
                <p className="big">So far {pair(here)}, and you are not home.</p>
                <p>
                  You began in town {begin} and are in town {at}. {cut ? "Only a round trip is a cycle that one can cut." : `Every ring on the map is town ${begin}. Go to any of them.`}
                </p>
              </>
            ) : cut ? (
              k ? (
                <>
                  <p className="big">The connecting map sees your trip.</p>
                  <p>
                    Let a be the part in A, the solid line. The rest, b, is broken. In the ring 3, 6, 4, 5 the border of a is {points(false)}, and in the ring 0, 1, 2 it is {points(true)}.
                  </p>
                  <p>
                    The coefficients add up to {signed(k)} in the one ring and to {signed(-k)} in the other. So the class of ∂a is not 0, and no cycles of A and of B have your trip as their sum, not even up to borders.
                  </p>
                </>
              ) : (
                <>
                  <p className="big">The connecting map sends your trip to 0.</p>
                  <p>
                    {ends.some((n) => n)
                      ? `The part in A, the solid line, has the border ${and([points(false), points(true)].filter(Boolean))}. In each ring the coefficients add up to 0, so this is a border in the ring.`
                      : parts.every((p) => p)
                        ? steps.length
                          ? "It lies in A altogether."
                          : "You have not left town " + begin + "."
                        : parts.some((p) => p)
                          ? "The part in A, the solid line, has no border at all."
                          : "It lies in B altogether."}
                  </p>
                  <p>{zero ? "So your trip comes from the halves. In fact it is a border." : "So your trip comes from the halves: up to borders, it is a cycle of A plus a cycle of B."}</p>
                </>
              )
            ) : zero ? (
              <>
                <p className="big">The sum is (0, 0), and your trip is a border.</p>
                <p>{!steps.length ? "You have not left the town. This is the trip without any steps." : many ? `On the map it encloses ${many === 1 ? "one triangle" : `${many} triangles`}${full.some(([, n]) => Math.abs(n) > 1) ? ", those counted more than once around which you go more than once" : ""}. The borders of these fields, with the right signs, add up to your trip.` : "Every road is travelled as often forwards as backwards. So your trip is already 0 as a sum of roads."}</p>
              </>
            ) : (
              <>
                <p className="big">The sum is {pair(here)}. No fields have your trip as their border.</p>
                <p>
                  You are in town {begin} again, but at another place of the map. The class of your trip is {inBasis(here)}, and the way you took does not matter.
                </p>
              </>
            )}
          </div>
          <div className="sixsteps" role="group" aria-label="The next step">
            {NAMES.map((n, s) => (
              <button key={n} type="button" disabled={!may(s)} onClick={() => go(s)}>
                {n}
              </button>
            ))}
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={!steps.length} onClick={() => own.set({ steps: steps.slice(0, -1) })}>
              One step back
            </button>
            <button type="button" className="drill__link" onClick={() => own.set({ start: at, steps: [] })}>
              A new trip from here
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
