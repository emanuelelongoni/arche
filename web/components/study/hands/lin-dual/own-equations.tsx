"use client";

import { Choose, Scrub, kept } from "../kit";
import { q, type Q } from "../lin-shared/exact";
import { Combination, Ratio, and } from "../lin-shared/parts";
import { dim, equations, stranger, type V3 } from "./equations";
import "./dual.css";

const own = kept<{ vs: V3[]; v: V3 }>({ vs: [[1, 1, 0], [0, 1, 1]], v: [1, 0, 0] });
const laws = kept<{ vs: V3[]; v: V3 }>({ vs: [[1, 1, 0], [0, 1, 1]], v: [2, 3, 1] });
const MORE: V3[] = [[1, 1, 0], [0, 1, 1], [1, 0, 2]];
const XYZ = [<i key="x">x</i>, <i key="y">y</i>, <i key="z">z</i>];
const Left = ({ v }: { v: Q[] }) => <Combination of={v.map((c, i) => ({ c, v: XYZ[i] }))} />;
const Said = ({ v }: { v: V3 }) => (
  <span className="triple">
    <Left v={v.map((n) => q(n))} /> = 0
  </span>
);
const NO = ["no equation", "one equation", "two equations", "three equations"];

/** Three numbers of a vector, or of an equation, that can be pulled. */
function Pull({ v, law, name, on }: { v: V3; law?: boolean; name: string; on: (v: V3) => void }) {
  return (
    <span className="triple">
      {!law && "("}
      {v.map((n, i) => (
        <span key={i}>
          {i > 0 && (law ? " + " : ", ")}
          <Scrub value={n} min={-5} max={5} px={18} label={`${name}, number ${i + 1}`} on={(to) => on(v.map((o, j) => (j === i ? to : o)) as V3)} />
          {law && <>&thinsp;{XYZ[i]}</>}
        </span>
      ))}
      {law ? " = 0" : ")"}
    </span>
  );
}

/** Vectors of the reader's own and the `equations` that hold for them, a `stranger` that is found out by one of these, and equations that `follow` from others. */
export default function OwnEquations({ show = "equations" }: { show?: "equations" | "stranger" | "follows" }) {
  const law = show === "follows";
  const store = law ? laws : own;
  const { vs, v } = store.use();
  const k = vs.length;
  const eqs = equations(vs);
  const { by, witness } = stranger(vs, v);
  const size = (
    <Scrub value={k} min={law ? 1 : 0} max={3} px={26} label={law ? "How many equations are given" : "How many vectors"} on={(n) => store.set({ vs: MORE.slice(0, n).map((o, i) => vs[i] ?? o) })} />
  );
  const list = (
    <div className="given">
      {vs.map((o, i) => (
        <p key={i}>
          <Pull v={o} law={law} name={`${law ? "Equation" : "Vector"} ${i + 1}`} on={(to) => store.set({ vs: vs.map((p, j) => (j === i ? to : p)) })} />
        </p>
      ))}
      {show !== "equations" && (
        <p className="given__asked">
          <Pull v={v} law={law} name={law ? "The equation in question" : "The stranger"} on={(to) => store.set({ v: to })} />
        </p>
      )}
    </div>
  );
  const d = dim(vs);
  const plain = !v.some(Boolean);
  return (
    <>
      <p>
        {law ? (
          <>
            Given {k === 1 ? "is" : "are"} {size} {k === 1 ? "equation" : "equations"}. Does the last one follow?
          </>
        ) : (
          <>
            {show === "equations" ? "You have" : "Your"} {size} {k === 1 ? "vector" : "vectors"}
            {show === "equations" ? ". Pull at the numbers." : ", and below a further one. Is it a combination?"}
          </>
        )}
      </p>
      {law && (
        <Choose
          names={["2, 3, 1", "1, 2, 3", "1, 0, −1"]}
          at={[[2, 3, 1], [1, 2, 3], [1, 0, -1]].findIndex((o) => o.join() === v.join())}
          on={(i) => store.set({ v: ([[2, 3, 1], [1, 2, 3], [1, 0, -1]] as V3[])[i] })}
          label="An equation to ask about"
        />
      )}
      <div className="duo duo--even">
        {list}
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          {show === "equations" ? (
            <>
              <p className="lab">Equations that hold for {k === 1 ? "it" : k ? "all of them" : "no vector in particular"}</p>
              <p className="big">{eqs.length ? and(eqs.map((e) => <Said key={e.join()} v={e} />)) : "Only 0 = 0."}</p>
              <p>
                {eqs.length === 0
                  ? "Three independent vectors leave no equation."
                  : eqs.length === 3
                    ? k
                      ? "Every equation holds for 0. All of them are combinations of these three."
                      : "Nothing is demanded, and every equation is allowed. All of them are combinations of these three."
                    : `All others are ${eqs.length === 1 ? "multiples of this one" : "combinations of these two"}.`}
              </p>
              <p>
                {k ? `Your ${k === 1 ? "vector spans" : "vectors span"} dimension ${d}, and ${NO[3 - d]} ${3 - d === 1 ? "is" : "are"} left: ${d} + ${3 - d} = 3.` : "0 + 3 = 3."}
                {d < k && k > 1 && " One of the vectors brought nothing new."}
              </p>
            </>
          ) : by ? (
            <>
              <p className="big">{law ? "Yes, it follows." : plain ? "0 is always a combination." : "Yes, it is a combination."}</p>
              <p>
                {law ? "Its left side is " : "It is "}
                <Combination
                  of={by.map((c, i) => ({
                    c,
                    v: law ? (
                      <span className="triple">
                        (<Left v={vs[i].map((n) => q(n))} />)
                      </span>
                    ) : (
                      <span className="triple">({vs[i].map((n) => (n < 0 ? `−${-n}` : n)).join(", ")})</span>
                    ),
                  }))}
                />
                .
              </p>
              <p>{law ? "Where the given ones are 0, this is 0, too." : "So every equation that holds for the others holds for it, too. No measurement can tell it from their span."}</p>
            </>
          ) : (
            <>
              <p className="big">{law ? "No, it does not follow." : "No, and one measurement shows it."}</p>
              <p>
                {law ? (
                  <>
                    Take (<i>x</i>, <i>y</i>, <i>z</i>) = <span className="triple">({witness.map((w, i) => <span key={i}>{i > 0 && ", "}<Ratio v={w} /></span>)})</span>. It satisfies {k === 1 ? "the given equation" : "all the given ones"}, but in the last one the left side is 1.
                  </>
                ) : (
                  <>
                    <Left v={witness} /> is {k ? `0 at your ${k === 1 ? "vector" : "vectors"} and ` : ""}1 at the further one.
                  </>
                )}
              </p>
              <p>{law ? "One solution is enough to refute it. And there is one whenever it is no combination." : "Anybody can check this in a moment. And there is such a measurement for every stranger."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
