"use client";

import { useRef, type ReactNode } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { fibres, injective, surjective, upTo, waysAfter, waysBefore } from "./maps";
import "./own-map.css";

/** The reader's own map: `f` holds the values, `m` is the size of the target. */
const own = kept<{ f: number[]; m: number }>({ f: [0, 2, 2], m: 4 });
const GIVEN = [
  { name: "merges and misses", f: [0, 2, 2], m: 4 },
  { name: "only misses", f: [2, 0, 3], m: 4 },
  { name: "only merges", f: [1, 0, 2, 1], m: 3 },
  { name: "neither", f: [1, 0, 2], m: 3 },
];
const [W, TOP, LOW] = [600, 46, 236];
const spread = (i: number, n: number) => W / 2 + (i - (n - 1) / 2) * 104;
const LETTERS = "abcde";
const and = (o: ReactNode[]) => (o.length < 2 ? o[0] : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;

function Fibres({ f, m }: { f: number[]; m: number }) {
  const k = fibres(f, m);
  const [once, all] = [injective(f, m), surjective(f, m)];
  return (
    <>
      <p className="big">{once && all ? "Exactly one arrow arrives everywhere: bijective." : once ? "Nowhere more than one: injective." : all ? "Everywhere at least one: surjective." : "Neither injective nor surjective."}</p>
      <p>
        {!once && `At ${k.findIndex((x) => x > 1) + 1} arrive ${k.find((x) => x > 1)}. `}
        {!all && `Nothing arrives at ${and(upTo(m).filter((y) => !k[y]).map((y) => y + 1))}. `}
        <span style={{ whiteSpace: "nowrap" }}>
          {k.join(" + ")} = {f.length}
        </span>
        , the number of arrows.
      </p>
    </>
  );
}

function After({ f, m }: { f: number[]; m: number }) {
  const k = fibres(f, m);
  const clash = k.findIndex((x) => x > 1);
  const free = upTo(m).filter((y) => !k[y]).map((y) => y + 1);
  if (clash >= 0) {
    const [x, z] = f.flatMap((v, i) => (v === clash ? [LETTERS[i]] : []));
    return (
      <>
        <p className="big">Yours cannot be undone afterwards.</p>
        <p>
          Both {x} and {z} go to {clash + 1}. A way back would have to send {clash + 1} to {x} and also to {z}.
        </p>
      </>
    );
  }
  const n = waysAfter(f, m);
  return (
    <>
      <p className="big">{n ? `Yours can be undone afterwards, in ${count(n, "way")}.` : "Yours is injective, and still there is no way back."}</p>
      <p>
        {!n
          ? "There is nowhere to go: the set above is empty."
          : !free.length
            ? "Every way back is forced, and nothing is left to choose."
            : `The green arrows are forced. ${and(free)} may go anywhere: ${count(f.length, "possibility", "possibilities")}${free.length > 1 ? " for each" : ""}, ${f.length}${"⁰¹²³⁴⁵"[free.length]} = ${n}.`}
      </p>
    </>
  );
}

function Before({ f, m }: { f: number[]; m: number }) {
  const k = fibres(f, m);
  const missed = k.indexOf(0);
  return missed >= 0 ? (
    <>
      <p className="big">Yours cannot be undone beforehand.</p>
      <p>Name an element that goes to {missed + 1}. There is none.</p>
    </>
  ) : (
    <>
      <p className="big">Yours can be undone beforehand, in {count(waysBefore(f, m), "way")}.</p>
      <p>
        {injective(f, m)
          ? "Each question has one answer, and nothing is left to choose."
          : `For each point below, choose one of the arrows that arrive there: ${k.join(" · ")} = ${waysBefore(f, m)}. The green arrows are one choice.`}
      </p>
    </>
  );
}

/** One map in three parts of the text: how many arrows arrive (`fibres`), the way back (`after`), and what to do beforehand (`before`). */
export default function OwnMap({ show = "fibres" }: { show?: "fibres" | "after" | "before" }) {
  const { f, m } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const n = f.length;
  const k = fibres(f, m);
  const send = (i: number, y: number) => own.set({ f: f.map((v, j) => (j === i ? clamp(y, 0, m - 1) : v)) });
  const size = (to: number) => own.set({ f: upTo(to).map((i) => f[i] ?? Math.min(i, m - 1)) });
  const target = (to: number) => own.set({ m: to, f: f.map((v) => Math.min(v, to - 1)) });
  /** An arrow that the way back uses: all of them afterwards, one for each point beforehand. */
  const used = (i: number) => (show === "after" ? k[f[i]] === 1 : show === "before" && f.indexOf(f[i]) === i);
  const Say = { fibres: Fibres, after: After, before: Before }[show];
  return (
    <>
      <p>
        {show === "fibres" ? "A map" : "Your map"} from <Scrub value={n} min={0} max={5} px={26} label="Size of the source" on={size} /> {n === 1 ? "letter" : "letters"} to <Scrub value={m} min={1} max={5} px={26} label="Size of the target" on={target} /> {m === 1 ? "number" : "numbers"}.{" "}
        {show === "fibres" && "Pull a letter to where its arrow shall go."}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m === m && g.f.join() === f.join())} on={(i) => own.set({ f: GIVEN[i].f, m: GIVEN[i].m })} label="A map to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} 306`} className="art" role="group" aria-label={n ? f.map((v, i) => `${LETTERS[i]} goes to ${v + 1}`).join(", ") : "No arrows"}>
          {f.map((v, i) => {
            const [x, y, up] = [spread(i, n), spread(v, m), used(i)];
            // The heads that arrive at one point stand side by side.
            const beside = (f.slice(0, i).filter((u) => u === v).length - (k[v] - 1) / 2) * 13;
            const [dx, dy] = [y + beside - x, LOW - TOP - 34];
            const l = Math.hypot(dx, dy);
            const at = (d: number, side: number) => `${x + (dx * d) / l + (dy * side) / l} ${TOP + 16 + (dy * d) / l - (dx * side) / l}`;
            return (
              <g key={i} className={up ? "arrow arrow--on" : "arrow"}>
                <path d={`M${at(0, 0)}L${at(l, 0)}`} />
                <path d={up && show !== "fibres" ? `M${at(9, 5)}L${at(0, 0)}L${at(9, -5)}` : `M${at(l - 9, 5)}L${at(l, 0)}L${at(l - 9, -5)}`} />
              </g>
            );
          })}
          {upTo(m).map((y) => (
            <g key={y}>
              <circle cx={spread(y, m)} cy={LOW} r={9} className={k[y] ? "dot-a" : "hole"} />
              <text x={spread(y, m)} y={LOW + 38} className="cap">
                {y + 1}
              </text>
              {show === "fibres" && (
                <text x={spread(y, m)} y={LOW + 62} className="num--pale">
                  {k[y]}
                </text>
              )}
            </g>
          ))}
          {f.map((v, i) => (
            <g key={i}>
              <Grip
                svg={svg}
                x={spread(i, n)}
                y={TOP}
                now={v + 1}
                min={1}
                max={m}
                kind="a"
                label={`Where ${LETTERS[i]} goes`}
                move={(x) => send(i, Math.round((x - spread(0, m)) / 104))}
                nudge={(d) => send(i, v + d)}
              />
              <text x={spread(i, n)} y={TOP - 20} className="cap">
                {LETTERS[i]}
              </text>
            </g>
          ))}
          {!n && (
            <text x={W / 2} y={TOP} className="cap">
              the empty set
            </text>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
          <Say f={f} m={m} />
        </div>
      </div>
    </>
  );
}
