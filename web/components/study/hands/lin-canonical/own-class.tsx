"use client";

import { Fragment } from "react";
import { Choose, Scrub, kept } from "../kit";
import { say } from "../lin-det/parts";
import { OwnTable, Triple } from "../lin-shared/parts";
import { SIX, complement, many, minimal, name, own as smallest, path, type M } from "./two";
import "./own-class.css";

const GIVEN: { name: string; T: M }[] = [
  { name: "a cycle", T: [[0, 0, 1], [1, 0, 0], [0, 1, 0]] },
  { name: "a shear", T: [[1, 1, 0], [0, 1, 0], [0, 0, 1]] },
  { name: "the identity", T: [[1, 0, 0], [0, 1, 0], [0, 0, 1]] },
  { name: "one that forgets", T: [[0, 0, 0], [1, 0, 0], [0, 0, 1]] },
];
const key = (T: M) => JSON.stringify(name(T));
const own = kept<{ T: M; v: number[]; seen: string[] }>({ T: GIVEN[0].T, v: [1, 0, 0], seen: [key(GIVEN[0].T)] });
const take = (T: M) => own.set({ T, seen: [...new Set([...own.now().seen, key(T)])] });

const Poly = ({ c }: { c: number[] }) => (
  <span className="nowrap">
    {c
      .map((x, n) => ({ x, n }))
      .filter(({ x }) => x)
      .reverse()
      .map(({ n }, i) => (
        <Fragment key={n}>
          {i > 0 && " + "}
          {n ? <i>t</i> : 1}
          {n > 1 && <sup>{n}</sup>}
        </Fragment>
      ))}
  </span>
);
const Name = ({ of }: { of: number[][] }) => (
  <>
    {of.map((c, i) => (
      <Fragment key={i}>
        {i > 0 && ", "}
        <Poly c={c} />
      </Fragment>
    ))}
  </>
);

/** A matrix of zeros and ones of the reader's own: the piece of one vector (`path`), or its name among the six (`six`). */
export default function OwnClass({ show = "path" }: { show?: "path" | "six" }) {
  const { T } = own.use();
  return (
    <>
      <p>Calculate modulo 2. Choose nine numbers, or take</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.T.join() === T.join())} on={(i) => take(GIVEN[i].T)} label="A matrix to begin with" />
      <div className="duo duo--class">
        <div className="class__own">
          <OwnTable of={T} on={take} min={0} max={1} />
        </div>
        {show === "six" ? <Six /> : <Path />}
      </div>
    </>
  );
}

function Path() {
  const { T, v } = own.use();
  const f = smallest(T, v);
  const d = f.length - 1;
  const mu = minimal(T);
  const W = complement(T, v);
  const p = path(T, v).slice(0, d + 1);
  return (
    <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
      <p>
        <i>v</i> = (
        {v.map((x, i) => (
          <Fragment key={i}>
            {i > 0 && ", "}
            <Scrub value={x} min={0} max={1} px={18} label={`Coordinate ${i + 1} of v`} on={(n) => own.set({ v: v.map((y, j) => (j === i ? n : y)) })} />
          </Fragment>
        ))}
        )
      </p>
      {!d ? (
        <p className="big">Take a vector that is not 0.</p>
      ) : (
        <>
          <p>
            {p.map((w, i) => (
              <Fragment key={i}>
                {i > 0 && " → "}
                <Triple v={w} />
              </Fragment>
            ))}
            . The last one {p[d].some(Boolean) ? "depends on those before it" : "is 0"}.
          </p>
          <p className="big">
            <Poly c={f} />
          </p>
          <p>
            This polynomial names the piece of <i>v</i>, which has the dimension {d}.{" "}
            {d === 3 ? (
              "It is the whole space."
            ) : f.length === mu.length ? (
              <>It is the minimal polynomial of the matrix. So the piece has a complement that is kept, for example the span of <Span W={W!} />.</>
            ) : (
              <>
                The minimal polynomial is <Poly c={mu} />.{" "}
                {W ? (
                  <>All the same there is a complement that is kept, the span of <Span W={W} />.</>
                ) : (
                  "And here no complement is kept."
                )}
              </>
            )}
          </p>
        </>
      )}
    </div>
  );
}
/** A subspace of dimension one or two, by a basis. */
const Span = ({ W }: { W: number[][] }) => (
  <>
    <Triple v={W[1]} />
    {W.length > 2 && (
      <>
        {" "}
        and <Triple v={W[2]} />
      </>
    )}
  </>
);

function Six() {
  const { T, seen } = own.use();
  const mine = name(T);
  const at = SIX.findIndex((s) => JSON.stringify(s) === JSON.stringify(mine));
  const met = SIX.filter((s) => seen.includes(JSON.stringify(s))).length;
  return (
    <div className="duo__say" aria-live="polite" style={{ "--say": "19em" } as React.CSSProperties}>
      <p className="big">
        <Name of={mine} />
      </p>
      <p>
        {at < 0
          ? say(`Your matrix is not invertible, since 0 is a root of the last polynomial. It has this name together with ${many(mine) - 1} other matrices.`)
          : many(mine) === 1
            ? "Your matrix is similar only to itself."
            : `Your matrix has ${many(mine) - 1} others that are similar to it.`}
      </p>
      <ul className="six">
        {SIX.map((s, i) => (
          <li key={i} data-now={i === at || undefined} data-met={seen.includes(JSON.stringify(s)) || undefined}>
            <span>
              <Name of={s} />
            </span>{" "}
            <span>{many(s)}</span>
          </li>
        ))}
      </ul>
      <p>{met === 6 ? "You have met all six. The numbers on the right add up to 168." : `You have met ${met} of the six. On the right stands how many matrices bear each name.`}</p>
    </div>
  );
}
