"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { centraliser, checks, classes, closure, conjugates, image, normaliser } from "./carried";
import { A4, D4, Q8, S3, S4, all, at, conj, fault, generated, same, size, sorted, touch, type Group } from "./groups";
import { El, PickSet, Pieces } from "./parts";
import { beside, count, list } from "./said";
import { Raised } from "./raised";

interface Mine {
  which: number;
  /** A subgroup H, and an element that is applied to it. */
  h: number[];
  a: number;
  /** Elements that commute with each other. */
  free: number[];
  /** Two sets that generate: T the group, S a subgroup. */
  t: number[];
  s: number[];
  /** Classes, by their first elements, that are united. */
  some: number[];
}
const by = (g: Group, names: string) => names.split(",").map((n) => at(g, n));
const first = (which: number, g: Group, h: string, a: string, t: string, s: string): Mine => ({ which, h: generated(g, by(g, h)), a: at(g, a), free: [0], t: by(g, t), s: by(g, s), some: [0] });
const GROUPS: { g: Group; name: string; mine: Mine }[] = [
  { g: S4, name: "permutations of 1, 2, 3, 4", mine: first(0, S4, "(1 2 3)", "(1 2)", "(1 2),(1 2 3 4)", "(1 2)(3 4),(1 3)(2 4)") },
  { g: D4, name: "symmetries of a square", mine: first(1, D4, "s", "r", "r,s", "s") },
  { g: S3, name: "permutations of 1, 2, 3", mine: first(2, S3, "(1 2)", "(1 3)", "(1 2),(1 2 3)", "(1 2)") },
  { g: Q8, name: "±1, ±i, ±j, ±k", mine: first(3, Q8, "i", "j", "i,j", "i") },
  { g: A4, name: "even permutations of 1, 2, 3, 4", mine: first(4, A4, "(1 2)(3 4)", "(1 2 3)", "(1 2 3),(1 2)(3 4)", "(1 2)(3 4)") },
];
const own = kept<{ mine: Mine | null }>({ mine: null });
const flip = (s: number[], x: number) => (s.includes(x) ? s.filter((y) => y !== x) : sorted([...s, x]));

function Normaliser({ g, h, a }: { g: Group; h: number[]; a: number }) {
  const [n, c, to] = [normaliser(g, h), centraliser(g, h), image(g, a, h)];
  const moved = h.filter((x) => conj(g, a, x) !== x);
  return (
    <Raised>
      <p className="big">
        {n.length} of {size(g)} elements carry H to itself, and {c.length === n.length ? "none of them moves anything in it" : c.length === 1 ? "one of them moves nothing in it" : `${c.length} of them move nothing in it`}.
      </p>
      <p>
        {g.names[a]} {same(to, h) ? (moved.length ? `carries H to itself, and ${g.names[moved[0]]} goes to ${g.names[conj(g, a, moved[0])]}.` : "commutes with each element of H.") : `carries H to {${list(g, to, 5)}}.`}
      </p>
      <p>
        {n.length === size(g) ? "So H is normal in the whole group." : `So the largest subgroup in which H is normal has ${n.length} elements${n.length === h.length ? ": it is H itself" : ""}.`} In {count(n.length / c.length, "way")} H can be moved within itself: {n.length} : {c.length} = {n.length / c.length}.
      </p>
    </Raised>
  );
}

function Free({ g, free }: { g: Group; free: number[] }) {
  const [a, c] = [generated(g, free), centraliser(g, free)];
  const rest = c.filter((x) => !a.includes(x));
  return (
    <Raised>
      <p className="big">{rest.length ? `${count(rest.length, "element")} may still come in.` : `Nothing more may come in. You have ${count(a.length, "element")}.`}</p>
      <p>
        {rest.length
          ? `Your subgroup {${list(g, a)}} is abelian. ${g.names[rest[0]]} commutes with all of it, so the two generate a larger abelian subgroup.`
          : `The subgroup {${list(g, a)}} is maximal abelian. What commutes with all of it lies in it.`}
      </p>
      {!rest.length && <p>Begin again with other elements. Do you always end at the same subgroup, or at least with the same number of elements?</p>}
    </Raised>
  );
}

function Closure({ g, s }: { g: Group; s: number[] }) {
  const [plain, c, n] = [generated(g, s), conjugates(g, s), closure(g, s)];
  return s.length ? (
    <Raised>
      <p className="big">
        {s.length === 1 ? "It generates" : "They generate"} {count(plain.length, "element")}, and with all conjugates {same(plain, n) ? "no more" : n.length}.
      </p>
      <p>
        The conjugates are {list(g, c, 9)}. {same(plain, n) ? "They all lie in the subgroup that was there before, so it was normal already." : `The normal closure is ${n.length === size(g) ? "the whole group" : `{${list(g, n, 13)}}`}.`}
      </p>
    </Raised>
  ) : (
    <p className="big">The empty set generates only the identity.</p>
  );
}

function Checks({ g, t, s }: { g: Group; t: number[]; s: number[] }) {
  const { n, of, out } = checks(g, t, s);
  const whole = generated(g, t);
  const full = whole.length === size(g);
  return (
    <Raised>
      <p className="big">
        {t.length} · {s.length} = {count(of.length, "check")} in place of {size(g)} · {n.length} = {size(g) * n.length}.
      </p>
      <p>
        S generates N, with {count(n.length, "element")}. {full ? "T generates the whole group." : `T generates only ${count(whole.length, "element")}.`}
      </p>
      <p>
        {out.length
          ? `${out.length === 1 ? "One check fails" : `${out.length} checks fail`}: ${g.names[out[0].a]} carries ${g.names[out[0].x]} to ${g.names[out[0].to]}, which is not in N. So N is not normal.`
          : !of.length
            ? "There is nothing to check."
            : `All of them succeed. For instance, ${g.names[of.at(-1)!.a]} carries ${g.names[of.at(-1)!.x]} to ${g.names[of.at(-1)!.to]}.`}{" "}
        {!out.length && (full ? "So N is normal, since the group is finite." : "So each element that T generates carries N to itself. About the others we know nothing yet.")}
      </p>
    </Raised>
  );
}

function Classes({ g, some }: { g: Group; some: number[] }) {
  const mine = classes(g).filter((c) => some.includes(c[0]));
  const set = sorted(mine.flat());
  const n = set.length;
  const divides = n > 0 && size(g) % n === 0;
  const f = fault(g, set);
  return (
    <Raised>
      <p className="big">
        {mine.length > 1 ? `${mine.map((c) => c.length).join(" + ")} = ` : ""}
        {n}
        {!n ? ". Nothing is chosen." : divides ? ` divides ${size(g)}.` : ` does not divide ${size(g)}.`}
      </p>
      {n > 0 && (
        <p>
          {f === null
            ? "And your set is closed under products. So it is a normal subgroup."
            : f === "e"
              ? "The identity is missing."
              : `${divides ? "But your set is no subgroup" : "So this is no subgroup"}: ${beside(g, ...f)} = ${g.names[g.t[f[0]][f[1]]]} is not in it.`}
        </p>
      )}
    </Raised>
  );
}

/** What conjugation does in a group: who carries a subgroup H to itself (`normaliser`), what commutes (`abelian`), the smallest normal subgroup around a set (`closure`), the test on generators (`checks`), and unions of classes (`classes`). */
export default function OwnSub({ show = "normaliser", begin = 0 }: { show?: "normaliser" | "abelian" | "closure" | "checks" | "classes"; begin?: number }) {
  const mine = own.use().mine ?? GROUPS[begin].mine;
  const { which, h, a, free, t, s, some } = mine;
  const g = GROUPS[which].g;
  const put = (c: Partial<Mine>) => own.set({ mine: { ...mine, ...c } });
  const [n, c] = [normaliser(g, h), centraliser(g, h)];
  const [span, may] = [generated(g, free), centraliser(g, free)];
  const [plain, conjs, whole] = [generated(g, s), conjugates(g, s), closure(g, s)];
  return (
    <Raised>
      <Choose names={GROUPS.map((q) => q.name)} at={which} on={(i) => own.set({ mine: GROUPS[i].mine })} label="Which group" />
      {show === "normaliser" && <PickSet g={g} name="H" set={h} look="on" on={(x) => put({ h: touch(g, h, x) })} />}
      {show === "checks" && <PickSet g={g} name="T" set={t} look="warm" on={(x) => put({ t: flip(t, x) })} />}
      {(show === "checks" || show === "closure") && <PickSet g={g} name="S" set={s} look="on" on={(x) => put({ s: flip(s, x) })} />}
      <div className={show === "checks" ? undefined : "duo"}>
        {show === "normaliser" ? (
          <Pieces all={[c, n.filter((x) => !c.includes(x)), all(g).filter((x) => !n.includes(x))].filter((p) => p.length)} label="Which elements carry H to itself" under="Green: they move nothing in H. Pale: they carry H to itself, but move some of its elements. The others carry H to another subgroup. Touch one of them.">
            {(x) => <El key={x} g={g} x={x} look={c.includes(x) ? "on" : n.includes(x) ? "soft" : undefined} ring={x === a} pressed={x === a} label={`Apply ${g.names[x]} to H`} on={() => put({ a: x })} />}
          </Pieces>
        ) : show === "abelian" ? (
          <div>
            <div className="cels cels--row">
              <div>
                {all(g).map((x) => (span.includes(x) || !may.includes(x) ? <El key={x} g={g} x={x} look={span.includes(x) ? "on" : "out"} /> : <El key={x} g={g} x={x} look="warm" label={`Take in ${g.names[x]}`} on={() => put({ free: generated(g, [...free, x]) })} />))}
              </div>
            </div>
            <p className="lab ckey">Green: your subgroup. Orange: these commute with all of it. Touch one to take it in, with all that is then generated.</p>
            <p className="cels__fill">
              <button type="button" className="btn" disabled={span.length === 1} onClick={() => put({ free: [0] })}>
                Begin again
              </button>
            </p>
          </div>
        ) : show === "closure" ? (
          <Pieces all={[plain, whole.filter((x) => !plain.includes(x)), all(g).filter((x) => !whole.includes(x))].filter((p) => p.length)} label="The subgroup that S generates, and its normal closure" under="First frame: what S generates. Second: what comes in with the conjugates. Orange: the conjugates of the elements of S.">
            {(x) => <El key={x} g={g} x={x} look={s.includes(x) ? "on" : conjs.includes(x) ? "warm" : whole.includes(x) ? "soft" : undefined} />}
          </Pieces>
        ) : show === "classes" ? (
          <Pieces all={classes(g)} label="The classes of the group" under="Each frame is a class. Touch an element to take in its class, or to leave it out." off={(p) => !some.includes(p[0])}>
            {(x, p) => <El key={x} g={g} x={x} look={some.includes(p[0]) ? "on" : undefined} pressed={some.includes(p[0])} on={() => put({ some: flip(some, p[0]) })} />}
          </Pieces>
        ) : null}
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "classes" ? "7.6em" : show === "checks" ? "10.5em" : show === "abelian" ? "14.2em" : "13em" } as CSSProperties}>
          {show === "normaliser" ? <Normaliser g={g} h={h} a={a} /> : show === "abelian" ? <Free g={g} free={free} /> : show === "closure" ? <Closure g={g} s={s} /> : show === "checks" ? <Checks g={g} t={t} s={s} /> : <Classes g={g} some={some} />}
        </div>
      </div>
    </Raised>
  );
}
