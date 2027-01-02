"use client";

import type { ReactNode } from "react";
import { kept } from "../kit";
import { Boxes, Count, Pick, count, listed, ways } from "../grp-shared/board";
import { type Group, type Subset, centraliser, conj, conjugate, conjugates, core, dihedral, alternating, elements, inside, isNormal, leftCosets, moved, mul, normaliser, order, quaternions, rightCosets, same, subName, subgroups, symmetric } from "../grp-shared/groups";

export const GROUPS: Group[] = [symmetric(3, "S₃"), dihedral(4, "D₄"), quaternions(), alternating(4, "A₄"), symmetric(4, "S₄")];
/** One subgroup from each family of conjugate ones. */
const kinds = (g: Group) => subgroups(g).filter((h, i, all) => !all.slice(0, i).some((k) => conjugates(g, h).some((c) => same(c, k))));
export const KINDS = GROUPS.map(kinds);

/** The reader's own subgroup: the group, the subgroup h, a second one k, the element m that moves, and a coset that was pressed. */
const FIRST = [
  { h: 1, m: 4 },
  { h: 2, m: 1 },
  { h: 2, m: 4 },
  { h: 2, m: 4 },
  { h: 8, m: 1 },
];
interface Own {
  g: number;
  h: number;
  m: number;
  box: number;
  k: Subset | null;
}
const own = kept<Own>({ g: 0, ...FIRST[0], box: 1, k: null });

const LETTERS = "D₄ holds the symmetries of a square with the corners 1, 2, 3, 4: r = (1 2 3 4) and s = (2 4).";
const el = (g: Group, xs: Subset) => listed(xs.map((x) => g.names[x]));
/** All of them, if they are few. */
const few = (g: Group, xs: Subset) => (xs.length > 8 ? count(xs.length, "element") : el(g, xs));

interface View {
  g: Group;
  h: Subset;
  m: number;
  box: number;
  k: Subset;
}
type Tool = (v: View) => { board: ReactNode; say: ReactNode };

const press = (m: number) => own.set({ m });
const open = (box: number) => own.set({ box });

/** How the group moves the cosets, and what leaves the chosen one in its place. */
const moves: Tool = ({ g, h, m, box }) => {
  const sets = leftCosets(g, h);
  const to = moved(g, m, sets);
  const stays = conjugate(g, sets[box][0], h);
  return {
    board: <Boxes g={g} sets={sets} label="The left cosets of H" head={(i) => (to[i] === i ? `${i + 1} stays` : `${i + 1} → ${to[i] + 1}`)} mark={(x) => (stays.includes(x) ? "on" : undefined)} now={m} at={box} onEl={press} onBox={open} />,
    say: (
      <>
        <p className="big">
          {g.names[m]} on the left: {ways(to)}.
        </p>
        <p>{m ? `Every element of a box is multiplied by ${g.names[m]}, and each box arrives whole.` : `To multiply by ${g.names[0]} changes nothing.`}</p>
        <p>
          Coset {box + 1} is left in its place by {few(g, stays)}, the green {stays.length === 1 ? "one" : "ones"}. {box === 0 ? "This is H itself." : same(stays, h) ? "This is H once more." : `This is ${g.names[sets[box][0]]} H ${g.names[g.inv[sets[box][0]]]}, and not H.`}
        </p>
      </>
    ),
  };
};

/** Left multiplication on right cosets: whether the names of one coset agree. */
const right: Tool = ({ g, h, m }) => {
  const sets = rightCosets(g, h);
  const to = sets.map((s) => [...new Set(s.map((x) => sets.findIndex((t) => t.includes(mul(g, m, x)))))].sort((a, b) => a - b));
  const broken = to.findIndex((t) => t.length > 1);
  const good = to.map(([t]) => t);
  const by = moved(g, m, leftCosets(g, h));
  const normal = isNormal(g, h);
  return {
    board: <Boxes g={g} sets={sets} label="The right cosets of H" head={(i) => `${i + 1} → ${to[i].map((t) => t + 1).join(" or ")}`} tone={(i) => (to[i].length > 1 ? "pale" : "on")} now={m} onEl={press} />,
    say:
      broken >= 0 ? (
        <>
          <p className="big">For {g.names[m]} the rule has no meaning.</p>
          <p>
            Coset {broken + 1} would go to {to[broken].map((t) => t + 1).join(" or to ")}, according to the element by which one calls it. These are right cosets of your H, and {g.names[m]} stands on the left.
          </p>
        </>
      ) : (
        <>
          <p className="big">
            For {g.names[m]} all names agree: {ways(good)}.
          </p>
          <p>{normal ? "Your H is normal. So this is so for every element, and right cosets are left cosets." : `But your H is not normal, so for some other element they do not agree. Look for one.`}</p>
          <p>{!normal && by.length ? `Those that behave are ${few(g, normaliser(g, h))}: they carry H to itself, if one conjugates by them.` : ""}</p>
        </>
      ),
  };
};

/** The elements that move no coset. */
const forgets: Tool = ({ g, h, m }) => {
  const sets = leftCosets(g, h);
  const to = moved(g, m, sets);
  const c = core(g, h);
  const all = conjugates(g, h);
  const still = to.every((t, i) => t === i);
  return {
    board: <Boxes g={g} sets={sets} label="The left cosets of H" head={(i) => (to[i] === i ? `${i + 1} stays` : `${i + 1} → ${to[i] + 1}`)} mark={(x) => (c.includes(x) ? "found" : h.includes(x) ? "on" : undefined)} now={m} onEl={press} />,
    say: (
      <>
        <p className="big">{c.length === 1 ? `Only ${g.names[0]} moves no coset. Nothing is forgotten.` : `${c.length} elements move no coset: ${few(g, c)}.`}</p>
        <p>
          {all.length === 1 ? "Your H is its only conjugate, so it is normal, and the core is all of H." : `Your H has ${all.length} conjugates, and ${c.length === 1 ? `only ${g.names[0]} lies in all of them` : "these are what they have in common"}.`}
        </p>
        <p>
          {g.names[m]} {still ? (m ? "is one of those that move nothing." : "moves nothing, of course.") : h.includes(m) ? `lies in H and leaves coset 1 in its place, but ${ways(to)}.` : `does not lie in H: ${ways(to)}.`}
        </p>
      </>
    ),
  };
};

/** The elements that act alike. */
const seen: Tool = ({ g, h, m }) => {
  const c = core(g, h);
  const sets = leftCosets(g, h);
  const alike = leftCosets(g, c);
  const n = sets.length;
  const all = upToFactorial(n);
  return {
    board: <Boxes g={g} sets={alike} label="Elements that move the cosets in the same way" tone={(i) => (alike[i].includes(m) ? "on" : undefined)} mark={(x) => (c.includes(x) ? "found" : undefined)} now={m} onEl={press} />,
    say: (
      <>
        <p className="big">
          {count(order(g), "element")}, {count(alike.length, "way")} to move the {count(n, "coset")} of H.
        </p>
        <p>
          Elements in one box do the same. With {g.names[m]} it is: {ways(moved(g, m, sets))}.
        </p>
        <p>{alike.length === all ? n === 1 ? "One thing can only stay where it is." : `${count(n, "thing")} have only ${all} permutations, so all occur.` : `${count(n, "thing")} can be permuted in ${all > 1e6 ? "far more" : all} ways. ${all > 1e6 ? "But" : `And ${alike.length} divides ${all}, but`} the others do not occur.`}</p>
      </>
    ),
  };
};
const upToFactorial = (n: number): number => (n < 2 ? 1 : n * upToFactorial(n - 1));

/** A second subgroup: whether its cosets move in the same way as those of the first. */
const alike: Tool = ({ g, h, k }) => {
  const sets = leftCosets(g, h);
  const has = sets.map((s) => conjugate(g, s[0], h));
  const found = has.findIndex((s) => same(s, k));
  const by = elements(g).filter((a) => same(conjugate(g, a, k), h));
  const maps = by.length / k.length;
  const other = leftCosets(g, k);
  const fixed = (x: number, cs: Subset[]) => moved(g, x, cs).filter((t, i) => t === i).length;
  const tells = elements(g).find((x) => fixed(x, sets) !== fixed(x, other));
  return {
    board: <Boxes g={g} sets={sets} label="The left cosets of H, each with what leaves it in its place" head={(i) => <>{subName(g, has[i])}</>} tone={(i) => (same(has[i], k) ? "on" : undefined)} at={found < 0 ? undefined : found} onBox={(i) => own.set({ k: has[i] })} />,
    say:
      found >= 0 ? (
        <>
          <p className="big">{same(h, k) ? "H and K are the same." : "The same action, seen from another point."}</p>
          <p>
            Over each coset of H stands the subgroup that leaves it in its place. {same(h, k) ? "Yours is over the first coset." : `K is among them, over ${g.names[sets[found][0]]} H.`} So gH ↦ gaK is an isomorphism, with a = {g.names[by[0]]}{by.length > 1 && (by.length > 2 ? ` or ${by.length - 1} others` : ` or ${g.names[by[1]]}`)}.
          </p>
          <p>{by.length === 1 ? "No other a will do." : maps === 1 ? `Though there are ${by.length} of these a, they all give the same map.` : `They give ${maps} different maps, for a and a′ give the same one only if aK = a′K.`}</p>
        </>
      ) : (
        <>
          <p className="big">Two different actions.</p>
          <p>No coset of H is left in its place by exactly the elements of K. So no conjugate of H is K.</p>
          <p>
            {sets.length !== other.length ? `The numbers of points differ: ${sets.length} and ${other.length}.` : tells !== undefined ? `Both have ${count(sets.length, "point")}. But ${g.names[tells]} leaves ${fixed(tells, sets)} of them in place in the first action and ${fixed(tells, other)} in the second.` : ""}
          </p>
        </>
      ),
  };
};

/** The conjugates of h, one for each coset of its normaliser. */
const conjugatesOf: Tool = ({ g, h }) => {
  const n = normaliser(g, h);
  const sets = leftCosets(g, n);
  const index = order(g) / h.length;
  return {
    board: <Boxes g={g} sets={sets} label="The left cosets of the normaliser" head={(i) => <>H becomes {subName(g, conjugate(g, sets[i][0], h))}</>} mark={(x) => (h.includes(x) ? "on" : n.includes(x) ? "other" : undefined)} />,
    say: (
      <>
        <p className="big">{sets.length === 1 ? "Your H has no conjugate but itself." : `Your H has ${sets.length} conjugates.`}</p>
        <p>
          The first box is the normaliser: {n.length === h.length ? "the elements of H, and no others" : `the ${count(h.length, "element")} of H and ${n.length - h.length} more`}. The elements of one box all carry H to the same subgroup. So there are {order(g)}/{n.length} = {sets.length}.
        </p>
        <p>
          The index of H is {index}, and {sets.length} divides it: {index} = {sets.length} · {index / sets.length}.
        </p>
      </>
    ),
  };
};

/** Where a map from G/H to G/K may send the coset H. */
const maps: Tool = ({ g, h, k, box }) => {
  const sets = leftCosets(g, k);
  const good = sets.map((s) => inside(h, conjugate(g, s[0], k)));
  const n = good.filter(Boolean).length;
  const at = Math.min(box, sets.length - 1);
  const mover = h.find((x) => moved(g, x, sets)[at] !== at);
  const from = order(g) / h.length;
  const a = g.names[sets[at][0]];
  return {
    board: <Boxes g={g} sets={sets} label="The left cosets of K" head={(i) => `${i + 1}${good[i] ? "" : ", moved by H"}`} tone={(i) => (good[i] ? "on" : "pale")} at={at} onBox={open} />,
    say: (
      <>
        <p className="big">{n ? `${Count(n, "map")} from G/H to G/K respect${n === 1 ? "s" : ""} the action.` : "No map from G/H to G/K respects the action."}</p>
        <p>
          {mover === undefined
            ? `H leaves coset ${at + 1} in its place. So the coset H may go there, and then gH goes to ${at ? `g ${a} K` : "gK"} for every g.`
            : `The coset H cannot go to coset ${at + 1}: ${g.names[mover]} lies in H, and it moves this one to coset ${moved(g, mover, sets)[at] + 1}.`}
        </p>
        <p>
          {mover !== undefined ? "" : `${count(from, "coset")} of H, ${count(sets.length, "coset")} of K: ${from === sets.length ? "it is an isomorphism." : `over each coset of K lie ${from / sets.length}.`}`}
        </p>
      </>
    ),
  };
};

/** The symmetries of the action on the cosets of h. */
const selves: Tool = ({ g, h, box }) => {
  const sets = leftCosets(g, h);
  const n = normaliser(g, h);
  const good = sets.map((s) => n.includes(s[0]));
  const free = n.length / h.length;
  const b = sets[box][0];
  const to = sets.map((s) => sets.findIndex((t) => t.includes(mul(g, s[0], b))));
  return {
    board: <Boxes g={g} sets={sets} label="The left cosets of H" head={(i) => (good[box] ? `${i + 1} → ${to[i] + 1}` : i + 1)} tone={(i) => (good[i] ? "on" : undefined)} at={box} onBox={open} />,
    say: (
      <>
        <p className="big">{free === 1 ? "This action has no symmetry but the identity." : `This action has ${free} symmetries.`}</p>
        <p>
          {good[box]
            ? box
              ? `H may go to coset ${box + 1}, because ${g.names[b]} lies in the normaliser. The rest is forced: ${ways(to)}.`
              : "If H stays, everything stays. Press another coset."
            : `H cannot go to coset ${box + 1}. What leaves that one in its place is ${subName(g, conjugate(g, b, h))}, and not H.`}
        </p>
        <p>{free === sets.length ? "H is normal, and it may go to any of its cosets." : `The normaliser has ${n.length} elements, and ${n.length}/${h.length} = ${free}.`}</p>
      </>
    ),
  };
};

/** All conjugates of h together. */
const union: Tool = ({ g, h, m }) => {
  const all = conjugates(g, h);
  const got = elements(g).filter((x) => all.some((c) => c.includes(x)));
  const lost = elements(g).filter((x) => !got.includes(x));
  const index = order(g) / h.length;
  const at = lost.includes(m) ? m : lost[0];
  return {
    board: (
      <>
        <Boxes g={g} sets={all} label="The conjugates of H" head={(i) => (i ? "a conjugate" : "H")} mark={(x) => (x ? "on" : "found")} />
        {lost.length > 0 && (
          <div style={{ marginTop: 9 }}>
            <Boxes g={g} sets={[lost]} label="The elements in no conjugate" head={() => "in none of them"} tone={() => "pale"} now={at} onEl={press} />
          </div>
        )}
      </>
    ),
    say:
      index === 1 ? (
        <>
          <p className="big">Your H is the whole group.</p>
          <p>The theorem leaves this case out, and here one sees why. Nothing is left over.</p>
        </>
      ) : (
        <>
          <p className="big">
            Together {got.length} of {order(g)} elements.
          </p>
          <p>
            There are at most {index} conjugates, each with {count(h.length - 1, "element")} besides {g.names[0]}. That allows {index} · {h.length - 1} + 1 = {index * (h.length - 1) + 1}. {got.length === index * (h.length - 1) + 1 ? "Yours take up all that is allowed." : all.length < index ? `But there ${all.length === 1 ? "is only one" : `are only ${all.length}`}.` : "But they share more than that."}
          </p>
          <p>
            {g.names[at]} lies in none of them. So it moves every coset of H.
          </p>
        </>
      ),
  };
};

/** The conjugates of one element, one for each coset of its centraliser. */
const ofElement: Tool = ({ g, m }) => {
  const c = centraliser(g, m);
  const sets = leftCosets(g, c);
  return {
    board: <Boxes g={g} sets={sets} label="The left cosets of the centraliser" head={(i) => `x becomes ${g.names[conj(g, sets[i][0], m)]}`} mark={(x) => (c.includes(x) ? "on" : undefined)} now={m} onEl={press} />,
    say: (
      <>
        <p className="big">
          x = {g.names[m]} has {sets.length === 1 ? "no conjugate but itself" : `${sets.length} conjugates`}.
        </p>
        <p>
          It commutes with {few(g, c)}, the green ones. {sets.length === 1 ? "That is everything." : `The elements of one box all turn it into the same element. So there are ${order(g)}/${c.length} = ${sets.length}.`}
        </p>
        <p>Press another element, and it becomes x.</p>
      </>
    ),
  };
};

const TOOLS = { moves, right, forgets, seen, alike, conjugates: conjugatesOf, maps, selves, union, element: ofElement };
const FIRST_WORDS: Partial<Record<keyof typeof TOOLS, string>> = {
  moves: "Press an element, and it moves the cosets. Press the head of a coset, and see what leaves it in its place.",
  right: "Now the boxes are the right cosets of your H. Press an element, and multiply by it on the left.",
  forgets: "Press an element, and see what it does to the cosets of your H.",
  seen: "The same H. Now the elements that move its cosets in the same way lie together.",
  alike: "Choose H, and then K, among the subgroups or by the head of a coset.",
  maps: "Choose H and K. Then press the head of a coset of K, and ask whether the coset H may go there.",
  selves: "Your H once more. Press the head of a coset, and try to send H there.",
};

/** One subgroup in many parts of the text. `show` says what is asked of it. */
export default function OwnCosets({ show = "moves" }: { show?: keyof typeof TOOLS }) {
  const o = own.use();
  const g = GROUPS[o.g];
  const kindsHere = KINDS[o.g];
  const h = kindsHere[o.h];
  const twoOf = show === "alike" ? subgroups(g).filter((s) => s.length === h.length) : kindsHere;
  const k = o.k ?? twoOf.find((s) => !same(s, h) && s.length === h.length) ?? h;
  const v = { g, h, k, m: o.m, box: Math.min(o.box, order(g) / (show === "maps" ? k.length : h.length) - 1) };
  const { board, say } = TOOLS[show](v);
  const list = show === "alike" ? (twoOf.some((s) => same(s, k)) ? twoOf : [...twoOf, k]) : twoOf.some((s) => same(s, k)) ? twoOf : [...twoOf, k];
  return (
    <>
      {FIRST_WORDS[show] && <p>{FIRST_WORDS[show]}</p>}
      <Pick what="The group" names={GROUPS.map((x) => x.name)} at={o.g} on={(i) => own.set({ g: i, ...FIRST[i], box: 1, k: null })} label="Which group" />
      {show !== "element" && <Pick what="H is" names={kindsHere.map((s) => subName(g, s))} at={o.h} on={(i) => own.set({ h: i, k: show === "maps" ? k : null })} label="Which subgroup is H" />}
      {(show === "alike" || show === "maps") && <Pick what="K is" names={list.map((s) => subName(g, s))} at={list.findIndex((s) => same(s, k))} on={(i) => own.set({ k: list[i] })} label="Which subgroup is K" />}
      <div className="duo duo--top">
        <div>{board}</div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {say}
          {g === GROUPS[1] && <p className="lab">{LETTERS}</p>}
        </div>
      </div>
    </>
  );
}
