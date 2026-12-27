"use client";

import { useState, type ReactNode } from "react";
import { divides, from1, isProduct, upTo, who, type Asked } from "./arrows";
import { Choose, Scrub } from "../kit";

const GAMES: Asked[] = [
  { n: 6, a: 2, b: 3 },
  { n: 12, a: 2, b: 6 },
];
const either = (o: number[]) => (o.length < 3 ? o.join(" or ") : `${o.slice(0, -1).join(", ")} or ${o.at(-1)}`);

/** A number is thought of, and told by two remainders. */
export function Remainders() {
  const [tab, setTab] = useState(0);
  const [own, setOwn] = useState<Asked>({ n: 12, a: 3, b: 4 });
  const [told, tell] = useState<string[]>([]);
  const [last, setLast] = useState<string | null>(null);
  const g = tab === 2 ? own : GAMES[tab];
  const every = (x: Asked) => upTo(x.a).flatMap((i) => upTo(x.b).map((j) => `${i},${j}`));
  const showAll = (x: Asked) => (tell(every(x)), setLast(null));
  const change = (c: Partial<Asked>) => {
    const next = { ...own, ...c };
    setOwn(next);
    showAll(next);
  };
  const number = (k: keyof Asked, max: number, label: string) => <Scrub value={own[k]} min={1} max={max} label={label} on={(v) => change({ [k]: v })} />;

  let say: ReactNode;
  if (last) {
    const [i, j] = last.split(",").map(Number);
    const w = who(g, i, j);
    say = (
      <>
        <p className="big">{!w.length ? "Then you made a mistake." : w.length === 1 ? `Your number was ${w[0]}.` : `It was ${either(w)}. I cannot tell.`}</p>
        <p>{!w.length ? `No number from 0 to ${g.n - 1} has the remainders ${i} and ${j}.` : `The remainders were ${i} on division by ${g.a} and ${j} on division by ${g.b}.`}</p>
      </>
    );
  } else if (told.length === g.a * g.b) {
    const c = upTo(g.a).flatMap((i) => upTo(g.b).map((j) => who(g, i, j).length));
    const none = c.filter((x) => !x).length;
    const many = c.filter((x) => x > 1).length;
    say = (
      <>
        <p className="big">
          {!none && !many ? "Every place is taken exactly once." : none && many ? "Some places are empty, and some are taken more than once." : none ? "Some places are empty." : "Some places are taken more than once."}
        </p>
        <p>
          {g.n} {g.n === 1 ? "number" : "numbers"} and {g.a} · {g.b} = {g.a * g.b} {g.a * g.b === 1 ? "place" : "places"}.{" "}
          {!none && !many
            ? "Each pair of answers belongs to one number."
            : `${[none && `${none} ${none === 1 ? "pair is" : "pairs are"} never said`, many && `${many} ${many === 1 ? "pair leaves" : "pairs leave"} me in doubt`].filter(Boolean).join(", and ")}.`}
        </p>
      </>
    );
  } else
    say = (
      <>
        <p className="big">Think of a number from 0 to {g.n - 1}.</p>
        <p>
          Now press the place of its two remainders, on division by {g.a} and by {g.b}.
        </p>
      </>
    );

  return (
    <>
      <Choose
        names={["0 to 5, by 2 and 3", "0 to 11, by 2 and 6", "Your own questions"]}
        at={tab}
        on={(i) => {
          setTab(i);
          if (i === 2) return showAll(own);
          tell([]);
          setLast(null);
        }}
        label="Which numbers"
      />
      {tab === 2 && (
        <p>
          There are {number("n", 48, "How many numbers")} numbers, and I ask for the remainders by {number("a", 6, "First divisor")} and by {number("b", 8, "Second divisor")}.
        </p>
      )}
      <div className="trick">
        <div className="grid" style={{ "--n": g.b } as React.CSSProperties}>
          <span className="grid__c">remainder by {g.b}</span>
          <span />
          {upTo(g.b).map((j) => (
            <b key={j}>{j}</b>
          ))}
          {upTo(g.a).map((i) => [
            <b key={i} className="grid__r">
              {i === 0 && <small>by {g.a}</small>}
              {i}
            </b>,
            ...upTo(g.b).map((j) => {
              const k = `${i},${j}`;
              const w = who(g, i, j);
              const on = told.includes(k);
              return (
                <button
                  key={k}
                  type="button"
                  aria-label={`Remainders ${i} and ${j}${on ? `: ${w.join(", ") || "no number"}` : ""}`}
                  data-on={on ? (!w.length ? "none" : w.length === 1 ? "one" : "many") : undefined}
                  data-last={last === k || undefined}
                  onClick={() => {
                    tell([...new Set([...told, k])]);
                    setLast(k);
                  }}
                >
                  {on && (w.length > 4 ? `${w.slice(0, 3).join(" ")} …` : w.join(" ") || "–")}
                </button>
              );
            }),
          ])}
        </div>
        <div>
          <div className="trick__say" aria-live="polite">
            {say}
          </div>
          <button type="button" className="drill__link" onClick={() => showAll(g)}>
            Show every place
          </button>
        </div>
      </div>
    </>
  );
}

/** Each claim: the last number is a product of the first two, where an arrow means "divides". */
const CLAIMS = [
  [12, 18, 3],
  [12, 18, 12],
  [12, 18, 6],
  [8, 20, 2],
  [9, 10, 1],
  [16, 24, 8],
  [30, 42, 3],
];
/** The reader is the opponent: a claim falls to one number that has both arrows and none to the claimed product. */
export function Refute() {
  const [r, setR] = useState(0);
  const [tried, setTried] = useState<number[]>([]);
  const [said, say] = useState<{ html: string; end?: "refuted" | "true" } | null>(null);
  const [x, y, p] = CLAIMS[r];
  const over = !!said?.end;
  const press = (s: number) => {
    if (over) return;
    setTried([...tried, s]);
    if (!divides(s, x) || !divides(s, y)) return say({ html: `${s} does not divide ${divides(s, x) ? y : x}. So it has no arrow there and may not ask.` });
    if (divides(s, p)) return say({ html: `${s} divides ${x} and ${y}, but it divides my ${p} as well. No harm done.` });
    say({ html: `${s} divides ${x} and ${y}, but not ${p}. So it has both arrows, and none to my ${p}.`, end: "refuted" });
  };
  return (
    <>
      <p className="lab">Be the opponent</p>
      <p className="big">
        I say that <b>{p}</b> is a product of <b>{x}</b> and <b>{y}</b>.
      </p>
      <p>
        Press a number <i>S</i> that has arrows to both, but none to mine.
      </p>
      <div className="refute">
        {from1(Math.min(x, y)).map((s) => (
          <button key={s} type="button" aria-label={`S = ${s}`} data-tried={tried.includes(s) ? (over && said.end === "refuted" && tried.at(-1) === s && !divides(s, p) ? "yes" : "no") : undefined} onClick={() => press(s)}>
            {s}
          </button>
        ))}
      </div>
      <p className="hands__acts">
        {!over && (
          <>
            <button
              type="button"
              className="drill__link"
              onClick={() =>
                divides(p, x) && divides(p, y)
                  ? say({ html: `${p} does divide ${x} and ${y}. This is not where the claim fails, if it fails.` })
                  : say({ html: `${p} does not divide ${divides(p, x) ? y : x}. It lacks one of its own two arrows.`, end: "refuted" })
              }
            >
              It does not divide both itself
            </button>
            <button
              type="button"
              className="drill__link"
              onClick={() => say(isProduct(x, y, p) ? { html: `Nothing refutes it. ${p} divides ${x} and ${y}, and every number that divides both divides ${p}.`, end: "true" } : { html: "Not so fast. This claim can be refuted." })}
            >
              It is one
            </button>
          </>
        )}
        {over && (
          <button
            type="button"
            className="btn btn--primary"
            onClick={() => {
              setR((r + 1) % CLAIMS.length);
              setTried([]);
              say(null);
            }}
          >
            The next claim
          </button>
        )}
      </p>
      <p className="refute__say" aria-live="polite">
        {said?.end === "refuted" && <b>Refuted. </b>}
        {said?.html}
      </p>
    </>
  );
}

const SPOTS: Record<string, [number, number]> = { P: [90, 60], Q: [390, 60], P2: [690, 60], X: [240, 260], Y: [540, 260] };
/** id, from, to, and for those with a name: the name, where on the arrow it stands, and how far beside it. */
const EDGES: [string, string, string, string?, number?, number?, number?][] = [
  ["f", "P", "Q", "f", 0.5, 0, -14],
  ["g", "Q", "P2", "g", 0.5, 0, -14],
  ["p0", "P", "X", "p", 0.5, -18, 4],
  ["q0", "P", "Y"],
  ["p1", "Q", "X", "p′", 0.27, -18, 4],
  ["q1", "Q", "Y", "q′", 0.27, 18, 4],
  ["p2", "P2", "X"],
  ["q2", "P2", "Y", "q", 0.5, 18, 4],
];
const WAYS: { says: ReactNode; path: string[]; note: ReactNode }[] = [
  {
    says: (
      <>
        <i>p</i> ∘ (<i>g</i> ∘ <i>f</i>)
      </>
    ),
    path: ["f", "g", "p2"],
    note: (
      <>
        From <i>P</i> to <i>Q</i>, back to <i>P</i>, and then down to <i>X</i>.
      </>
    ),
  },
  {
    says: (
      <>
        <i>p</i>′ ∘ <i>f</i>
      </>
    ),
    path: ["f", "p1"],
    note: (
      <>
        <i>g</i> keeps the projections: <i>p</i> ∘ <i>g</i> = <i>p</i>′. So one may go down from <i>Q</i>.
      </>
    ),
  },
  {
    says: <i>p</i>,
    path: ["p0"],
    note: (
      <>
        <i>f</i> keeps them too: <i>p</i>′ ∘ <i>f</i> = <i>p</i>. So one may go down at once.
      </>
    ),
  },
];

/** Two products of the same factors: three ways down to X, which are one arrow. */
export function ThereAndBack() {
  const [at, set] = useState(0);
  return (
    <>
      <div className="round__eq" role="group" aria-label="Three ways down to X">
        {WAYS.map((w, i) => [
          i > 0 && <span key={`e${i}`}>=</span>,
          <button key={i} type="button" aria-pressed={i === at} onClick={() => set(i)}>
            {w.says}
          </button>,
        ])}
      </div>
      <svg viewBox="0 0 780 300" className="art art--square round" role="img" aria-label="P, Q and again P, each with its arrows to X and Y">
        {EDGES.map(([id, a, b, name, t = 0, dx = 0, dy = 0]) => {
          const [[x1, y1], [x2, y2]] = [SPOTS[a], SPOTS[b]];
          const l = Math.hypot(x2 - x1, y2 - y1);
          const [ux, uy] = [(x2 - x1) / l, (y2 - y1) / l];
          const [ex, ey] = [x2 - ux * 34, y2 - uy * 34];
          return (
            <g key={id} className="edge" data-on={WAYS[at].path.includes(id) || undefined}>
              <path d={`M${x1 + ux * 30} ${y1 + uy * 30}L${ex} ${ey}M${ex - ux * 10 - uy * 6} ${ey - uy * 10 + ux * 6}L${ex} ${ey}L${ex - ux * 10 + uy * 6} ${ey - uy * 10 - ux * 6}`} />
              {name && (
                <text x={x1 + (x2 - x1) * t + dx} y={y1 + (y2 - y1) * t + dy} className="sym">
                  {name}
                </text>
              )}
            </g>
          );
        })}
        {Object.entries(SPOTS).map(([k, [x, y]]) => (
          <text key={k} x={x} y={y + 8} className="obj">
            {k[0]}
          </text>
        ))}
      </svg>
      <p className="round__say" aria-live="polite">
        {WAYS[at].note}
      </p>
    </>
  );
}
