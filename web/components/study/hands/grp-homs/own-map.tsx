"use client";

import { useState } from "react";
import { Choose, Scrub, kept } from "../kit";
import { gcd, mod, upTo } from "../grp-foundations/groups";
import { divisors } from "../grp-foundations/integers";
import { Arrow, Dial, hour, type Look } from "../grp-foundations/parts";
import { and, count, short } from "../grp-foundations/said";
import { allowed, fibres, fits, nearest, part } from "./maps";
import "./own-map.css";

/** The reader's homomorphism x ↦ s·x from the residues modulo m to those modulo n. */
const own = kept({ m: 12, n: 12, s: 8 });
/** The coupling of two dials, which may fail. */
const dials = kept({ m: 12, n: 18, s: 4 });
const [MOST, DOTS] = [18, 24];

function Head({ children }: { children?: React.ReactNode }) {
  const { m, n, s } = own.use();
  return (
    <p>
      Your map sends <i>x</i> to <Scrub value={s} min={0} max={n - n / gcd(m, n)} step={n / gcd(m, n)} label="The factor s" on={(v) => own.set({ s: v })} />
      <i>x</i>, from ℤ/
      <Scrub value={m} min={1} max={MOST} label="The modulus of the source" on={(v) => own.set({ m: v, s: nearest(v, n, s) })} /> to ℤ/
      <Scrub value={n} min={1} max={MOST} label="The modulus of the target" on={(v) => own.set({ n: v, s: nearest(m, v, s) })} />. {children}
    </p>
  );
}

/** The fibres side by side. Values that are not reached stand behind them, if they are wanted. */
function Fibres({ look, now, pick, mark, missed }: { look: (x: number) => Look; now?: number; pick?: (x: number) => void; mark?: (v: number) => boolean; missed?: boolean }) {
  const { m, n, s } = own.use();
  const all = fibres(m, n, s);
  const none = missed ? upTo(n).filter((v) => !all.some((f) => f.value === v)) : [];
  return (
    <div className="fibres" role="group" aria-label="The elements, sorted by their values">
      {all.map((f) => (
        <div key={f.value} className="fibre" data-now={(now !== undefined && f.from.includes(now)) || undefined}>
          {f.from.map((x) => (
            <button key={x} type="button" data-look={look(x)} aria-label={`${x}, with the value ${f.value}`} aria-pressed={x === now} onClick={() => pick?.(x)}>
              {x}
            </button>
          ))}
          <span className="fibre__v">{mark?.(f.value) ? <b>{f.value}</b> : f.value}</span>
        </div>
      ))}
      {none.map((v) => (
        <div key={v} className="fibre" data-empty="">
          <span className="fibre__v">{mark?.(v) ? <b>{v}</b> : v}</span>
        </div>
      ))}
    </div>
  );
}

function Kernel() {
  const { m, n, s } = own.use();
  const [a, setA] = useState(1);
  const at = Math.min(a, m - 1);
  const K = fibres(m, n, s)[0].from;
  const mine = fibres(m, n, s).find((f) => f.from.includes(at))!;
  return (
    <>
      <Head>Each box holds the elements with one value. The orange ones are the kernel. Touch an element.</Head>
      <Fibres look={(x) => (mine.from.includes(x) ? "on" : K.includes(x) ? "soft" : undefined)} now={at} pick={setA} />
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.4em" } as React.CSSProperties}>
        <p className="big">
          {K.length === 1 ? "The kernel is {0}, and no value is taken twice." : `Every value that is reached is reached ${K.length === 2 ? "twice" : `${K.length} times`}.`}
        </p>
        <p>
          {at} has the value {mine.value}. {K.length === 1 ? "No other element has it." : `Add to ${at} the elements ${short(K)} of the kernel: this gives ${short(K.map((k) => mod(at + k, m)))}${at + K.at(-1)! >= m ? ` modulo ${m}` : ""}, and these are all elements with the value ${mine.value}.`}
        </p>
      </div>
    </>
  );
}

function Steps() {
  const { m, n, s } = own.use();
  const all = fibres(m, n, s);
  const [k, r] = [all[0].from.length, all.length];
  return (
    <>
      <Head>Each box is a coset of the kernel. Values that are not reached have an empty box.</Head>
      <Fibres look={(x) => (all[0].from.includes(x) ? "soft" : undefined)} missed />
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.6em" } as React.CSSProperties}>
        <p className="big">
          {m} = {k} · {r}: the kernel has {count(k, "element")}, the image {r}.
        </p>
        <p>
          {k === m ? "Everything is forgotten. " : k === 1 ? "Nothing is forgotten. " : `Forgotten is the difference between the ${k} elements of a box. `}
          The quotient has {count(r, "element")} and is a copy of the image.{" "}
          {r === n ? "The image is all of the target." : `It is not a copy of ℤ/${n}, for ${count(n - r, "element")} of the target ${n - r === 1 ? "is" : "are"} not reached.`}
        </p>
        <p>With {count(m, "element")} in the source, the image can only have {and(divisors(m)).replace(" and ", " or ")} {m === 1 ? "element" : "elements"}, whatever the target is.</p>
      </div>
    </>
  );
}

function Travel() {
  const { m, n, s } = own.use();
  const [{ up, d }, put] = useState({ up: 0, d: 2 });
  const sizes = divisors(up ? n : m);
  const at = sizes.includes(d) ? d : sizes.at(-1)!;
  const mine = part(up ? n : m, at);
  const K = fibres(m, n, s)[0].from;
  const image = [...new Set(upTo(m).map((x) => mod(s * x, n)))];
  const down = up ? mine : [...new Set(mine.map((x) => mod(s * x, n)))];
  const back = upTo(m).filter((x) => down.includes(mod(s * x, n)));
  const cut = mine.filter((v) => image.includes(v)).sort((a, b) => a - b);
  return (
    <>
      <Choose names={["down and up again", "up and down again"]} at={up} on={(i) => put({ up: i, d: 2 })} label="Which way first" />
      <Head>The first box is the kernel.</Head>
      <p>
        Begin {up ? "below" : "above"}, with the subgroup of{" "}
        <Scrub value={sizes.indexOf(at)} min={0} max={sizes.length - 1} px={26} label="The size of the subgroup" show={(i) => sizes[i]} on={(i) => put({ up, d: sizes[i] })} /> {at === 1 ? "element" : "elements"}.
      </p>
      <Fibres look={(x) => (back.includes(x) ? (up || mine.includes(x) ? "on" : "soft") : undefined)} mark={(v) => down.includes(v)} missed={!!up} />
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.4em" } as React.CSSProperties}>
        {up ? (
          <>
            <p className="big">{cut.length === mine.length ? "It comes down again unchanged." : `Of ${count(mine.length, "element")} only ${cut.length} ${cut.length === 1 ? "comes" : "come"} back.`}</p>
            <p>
              Above {short(mine)} lie {short(back)}. {cut.length === mine.length ? "For every element of it is reached." : `These have only the ${cut.length === 1 ? "value" : "values"} ${short(cut)}. What lies outside the image has been cut away.`}
            </p>
          </>
        ) : (
          <>
            <p className="big">{back.length === mine.length ? "It comes up again unchanged." : `${count(mine.length, "element")} went down, and ${back.length} come up.`}</p>
            <p>
              {and(mine)} {mine.length === 1 ? "has the value" : down.length === 1 ? "have the value" : "have the values"} {short([...down].sort((a, b) => a - b))}.{" "}
              {back.length === mine.length ? "It contains the kernel, and so nothing is added." : `The subgroup does not contain the whole kernel ${short(K)}. But each box that it meets comes up in full.`}
            </p>
          </>
        )}
      </div>
    </>
  );
}

function Dials({ all }: { all: boolean }) {
  const { m, n, s } = dials.use();
  const good = fits(m, n, s);
  const list = allowed(m, n);
  const image = upTo(n / gcd(n, s)).map((i) => mod(i * s, n));
  const each = m / image.length;
  return (
    <>
      <p>
        The first dial has <Scrub value={m} min={1} max={DOTS} label="Marks on the first dial" on={(v) => dials.set({ m: v })} /> {m === 1 ? "mark" : "marks"}, the second <Scrub value={n} min={1} max={DOTS} label="Marks on the second dial" on={(v) => dials.set({ n: v, s: Math.min(s, v - 1) })} />. With each step of the first the second goes on by <Scrub value={s} min={0} max={n - 1} label="Marks for each step" on={(v) => dials.set({ s: v })} />.
      </p>
      {all && <Choose names={list.map(String)} at={list.indexOf(s)} on={(i) => dials.set({ s: list[i] })} label="The steps that are allowed" />}
      <div className="duo">
        <Dial names={upTo(n).map(String)} look={(i) => (image.includes(i) ? (good ? "on" : "soft") : undefined)} label={`The second dial. It visits ${image.join(", ")}.`}>
          {s > 0 && image.map((x) => <Arrow key={x} from={hour(x, n)} to={hour(mod(x + s, n), n)} head={image.length !== 2} look={good ? "on" : "soft"} />)}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{good ? "This is a homomorphism." : "They do not stay together."}</p>
          <p>
            After {count(m, "step")} the first dial is back at 0. The second has gone {m} · {s} = {m * s} marks, {good ? (m * s ? `and this is a multiple of ${n}` : "so it has not moved at all") : `and stands at ${mod(m * s, n)}. So 0 would have two values, 0 and ${mod(m * s, n)}`}.
          </p>
          {all ? (
            <>
              <p>
                {list.length === 1 ? "Only one step is allowed, 0" : `${list.length} steps are allowed`}, for gcd({m}, {n}) = {list.length}.{" "}
                {good && (each === 1 ? "This one is injective." : `This one has an image with ${count(image.length, "element")}, and each is reached from ${each} marks.`)}
              </p>
            </>
          ) : (
            <p>{good && (each === 1 ? "Each mark that is visited is reached from one mark of the first dial." : `Each mark that is visited is reached from ${each} marks of the first dial.`)}</p>
          )}
        </div>
      </div>
    </>
  );
}

/** One homomorphism x ↦ s·x: its fibres (`kernel`), the first isomorphism theorem for it (`steps`), subgroups sent there and back (`travel`), two dials to be coupled (`dials`) and all couplings (`all`). */
export default function OwnMap({ show = "kernel" }: { show?: "kernel" | "steps" | "travel" | "dials" | "all" }) {
  if (show === "dials" || show === "all") return <Dials all={show === "all"} />;
  return show === "steps" ? <Steps /> : show === "travel" ? <Travel /> : <Kernel />;
}
