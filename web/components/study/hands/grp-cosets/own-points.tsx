"use client";

import { useState, type CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { meet, order, products, rightCosets, same, size, type Group } from "./groups";
import { El, Pieces } from "./parts";
import { SETTINGS, bothSides, carried, change, choices, complements, cosetsOf, named, type Setting } from "./points";
import { and, beside, count, list, sup, tight } from "./said";
import { Raised } from "./raised";


/** The points that the reader has chosen, one in each left coset of H, for each group that was looked at. */
export const own = kept<{ now: string | null; points: Record<string, number[]> }>({ now: null, points: {} });

const written = (g: Group, t: number, h: number) => (g.sum ? `${g.names[t]} + ${g.names[h]}` : beside(g, t, h));
/** How many ways there are to choose, as a power. */
const many = ({ g, h }: Setting) => `${h.length}${sup(size(g) / h.length)} = ${h.length ** (size(g) / h.length)}`;

function Names({ s, points, last }: { s: Setting; points: number[]; last: number }) {
  const { g, h } = s;
  const [t] = named(s, points, last);
  const coset = cosetsOf(s).find((c) => c.includes(t))!;
  return (
    <Raised>
      <p className="big">
        {g.names[t]} stands for {count(coset.length, "element")}.
      </p>
      <p>{coset.map((x) => `${g.names[x]} = ${written(g, t, named(s, points, x)[1])}`).join(", ")}.</p>
      <p>
        So each of the {size(g)} elements has one name: a point, and an element of H. There are {many(s)} ways to choose the points, since in each of the {size(g) / h.length} cosets there are {h.length} to choose from.
      </p>
    </Raised>
  );
}

function Carry({ s, points }: { s: Setting; points: number[] }) {
  const { g } = s;
  const [bad, best] = [carried(s, points), complements(s)];
  const all = points.length ** 2;
  const one = bad.find(([a, b]) => a && b) ?? bad[0];
  const rest = one && named(s, points, g.t[one[0]][one[1]]);
  return (
    <Raised>
      <p className="big">{one ? `In ${bad.length} of ${all} places something is carried.` : "Nothing is carried: your points form a subgroup."}</p>
      {one && (
        <p>
          {beside(g, ...one)} = {g.names[g.t[one[0]][one[1]]]} is not a point. It is {written(g, ...rest)}, and {g.names[rest[1]]} is carried.
        </p>
      )}
      <p>
        {best.length ? `Of the ${many(s)} choices of points, ${best.length === 1 ? "one is a subgroup" : `${best.length} are subgroups`}.` : `You may try all ${many(s)} choices: none of them is a subgroup.`}
      </p>
    </Raised>
  );
}

function Sides({ s, points }: { s: Setting; points: number[] }) {
  const { g, h } = s;
  const right = rightCosets(g, h);
  const [two, none] = [right.find((c) => meet(c, points).length > 1), right.find((c) => !meet(c, points).length)];
  const all = choices(s);
  return (
    <Raised>
      <p className="big">{two ? "One in each left coset, but not in each right one." : "Your points serve on both sides."}</p>
      {two && none && (
        <p>
          {and(meet(two, points).map((x) => g.names[x]))} lie in one right coset, and {`{${list(g, none)}}`} has no point.
        </p>
      )}
      <p>
        {right.every((c) => cosetsOf(s).some((d) => same(c, d)))
          ? "Here the left cosets are the right cosets, so every choice serves on both sides."
          : `Of the ${many(s)} choices, ${all.filter((p) => bothSides(s, p)).length} serve on both sides.`}
      </p>
    </Raised>
  );
}

/** The order of the coset of x in the quotient, for a normal H. */
const above = ({ g, h }: Setting, x: number) => {
  let [k, p] = [1, x];
  while (!h.includes(p)) [k, p] = [k + 1, g.t[p][x]];
  return k;
};
function Orders({ s, last }: { s: Setting; last: number }) {
  const { g } = s;
  const passes = (c: number[]) => c.some((x) => order(g, x) === above(s, x));
  const cosets = cosetsOf(s);
  const coset = cosets.find((c) => c.includes(last))!;
  const bad = cosets.filter((c) => !passes(c));
  const best = complements(s);
  const orders = [...new Set(coset.map((x) => order(g, x)))].sort((a, b) => a - b);
  return (
    <Raised>
      <p className="big">{bad.length ? (bad.length === 1 ? "One coset does not pass the test." : `${bad.length} cosets do not pass the test.`) : "Every coset passes the test."}</p>
      <p>
        The coset {`{${list(g, coset, 7)}}`} has order {above(s, last)}, and its elements have {orders.length === 1 ? `order ${orders[0]}` : `the orders ${and(orders)}`}. {passes(coset) ? "So it passes." : "So it does not pass."}
      </p>
      <p>
        {bad.length ? "One such coset is enough: H has no complement." : best.length === 0 ? "And yet H has no complement. The test can show that there is none, but not that there is one." : best.length === 1 ? "Here H has one complement." : `Here H has ${best.length} complements.`}
      </p>
    </Raised>
  );
}

/** A group cut into the left cosets of H, with one point chosen in each. What the points do: they name all elements (`names`), something is carried in their products (`carry`), they may serve for the right cosets too (`sides`). Or the orders of all elements, beside those of their cosets (`orders`). */
export default function OwnPoints({ show = "names", groups = ["s3", "z12", "d4z"] }: { show?: "names" | "carry" | "sides" | "orders"; groups?: string | string[] }) {
  const { now, points: kept_ } = own.use();
  const offered = [groups].flat();
  const [last, setLast] = useState<Record<string, number>>({});
  const [turn, setTurn] = useState(0);
  const key = now && offered.includes(now) ? now : offered[0];
  const s = SETTINGS[key];
  const { g, h } = s;
  const points = kept_[key] ?? s.points;
  const put = (p: number[]) => own.set({ now: key, points: { ...kept_, [key]: p } });
  const best = show === "carry" ? complements(s) : [];
  const mark = (x: number) => show === "orders" ? (
    <El key={x} g={g} x={x} look={order(g, x) === above(s, x) ? "on" : undefined} ring={x === (last[key] ?? points[1])} pressed={x === (last[key] ?? points[1])} under={order(g, x)} on={() => setLast({ ...last, [key]: x })} />
  ) : (
    <El
      key={x}
      g={g}
      x={x}
      look={points.includes(x) ? "on" : undefined}
      pressed={points.includes(x)}
      label={`Take ${g.names[x]} as the point of its coset`}
      under={show === "names" ? tight(g, named(s, points, x)[1]) : undefined}
      on={() => {
        put(change(s, points, x));
        setLast({ ...last, [key]: x });
      }}
    />
  );
  return (
    <Raised>
      <Choose names={offered.map((k) => SETTINGS[k].name)} at={offered.indexOf(key)} on={(i) => own.set({ now: offered[i] })} label="The subgroup H and the group" />
      <div className="duo">
        <div>
          <Pieces all={cosetsOf(s)} label="The left cosets of H" under={show === "orders" ? `Each frame is a coset of H = {${list(g, h, 6)}}. Below each element stands its order. It is green if its coset has the same order. Touch an element to look at its coset.` : `Each frame is a left coset of H = {${list(g, h, 6)}}. Touch an element to make it the point of its coset${show === "names" ? ". Below each element stands what is still missing, seen from the point" : ""}.`}>
            {mark}
          </Pieces>
          {show === "sides" && (
            <div className="points__right">
              <Pieces all={rightCosets(g, h)} label="The right cosets of H" under="The same elements, cut into right cosets.">
                {(x) => <El key={x} g={g} x={x} look={points.includes(x) ? "on" : undefined} />}
              </Pieces>
            </div>
          )}
          {show === "carry" && best.length > 0 && (
            <p className="cels__fill points__best">
              <button
                type="button"
                className="btn"
                onClick={() => {
                  const next = best[turn % best.length];
                  put(cosetsOf(s).map((c) => meet(c, next)[0]));
                  setTurn(turn + 1);
                }}
              >
                {best.length > 1 ? "Show one that is a subgroup, and then the next" : "Show the one that is a subgroup"}
              </button>
            </p>
          )}
        </div>
        <div>
          {show === "carry" && (
            <div className="ctable points__table" role="img" aria-label={`The products of the points. ${carried(s, points).length} of them are not points.`} style={{ "--n": points.length } as CSSProperties}>
              <i />
              {points.map((b) => (
                <i key={b}>{tight(g, b)}</i>
              ))}
              {points.map((a) => [
                <i key={`n${a}`}>{tight(g, a)}</i>,
                ...points.map((b) => {
                  const [t, c] = named(s, points, products(g, [a], [b])[0]);
                  return <El key={`${a},${b}`} g={g} x={t} look={c ? "warm" : "soft"} under={c ? tight(g, c) : "\u00a0"} />;
                }),
              ])}
            </div>
          )}
          {show === "carry" && <p className="lab ckey points__key">In the table: the point of each product. What is carried stands below it, on orange.</p>}
          <div className="duo__say" aria-live="polite" style={{ "--say": show === "sides" ? "11em" : "13em" } as CSSProperties}>
            {show === "names" ? <Names s={s} points={points} last={last[key] ?? points[1]} /> : show === "carry" ? <Carry s={s} points={points} /> : show === "sides" ? <Sides s={s} points={points} /> : <Orders s={s} last={last[key] ?? points[1]} />}
          </div>
        </div>
      </div>
    </Raised>
  );
}
