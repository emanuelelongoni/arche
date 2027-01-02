"use client";

import { Scrub, kept } from "../kit";
import { Choose, Say, Up } from "../ring-shared/parts";
import { norm, quotient, text, times, type Two } from "./numbers-root-two";

const own = kept<{ x: Two; y: Two }>({ x: [3, -1], y: [5, 3] });
const GIVEN: { name: string; x: Two; y: Two }[] = [
  { name: "from the text", x: [3, -1], y: [5, 3] },
  { name: "the two factors of 7", x: [3, 1], y: [3, -1] },
  { name: "only one divides", x: [0, 1], y: [4, 1] },
];
const MOST = 99;

/** Two numbers a + b√2 of the reader's own. Do they differ by a unit (`unit`), and how do their ideals lie (`ideals`)? */
export default function OwnPairOfNumbers({ show = "unit" }: { show?: "unit" | "ideals" }) {
  const { x, y } = own.use();
  const [nx, ny] = [norm(x), norm(y)].map(Math.abs);
  const [there, back] = [quotient(y, x), quotient(x, y)];
  // Does x divide y, and y divide x? Zero is divided by everything and divides only itself.
  const [down, up] = [!!there || !ny, !!back || !nx];
  const both = down && up;
  const [X, Y] = [text(x), text(y)];
  const pull = (key: "x" | "y", i: 0 | 1) => (
    <Scrub value={own.now()[key][i]} min={-MOST} max={MOST} px={10} label={`${i ? "Part with √2" : "Whole part"} of ${key}`} on={(v) => own.set({ [key]: own.now()[key].map((o, k) => (k === i ? v : o)) as Two })} />
  );
  const moved = (u: Two) => {
    const to = times(y, u);
    return to.every((v) => Math.abs(v) <= MOST) ? to : null;
  };
  const [more, less] = [moved([1, 1]), moved([-1, 1])];
  const wrap = (t: string) => (/ /.test(t) ? `(${t})` : t);
  return (
    <Up>
      <p>
        {show === "unit" ? "Two numbers of your own" : "Your two numbers again"}: <i>x</i> = {pull("x", 0)} + {pull("x", 1)} √2 and <i>y</i> = {pull("y", 0)} + {pull("y", 1)} √2.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.x.join() === x.join() && g.y.join() === y.join())} on={(i) => own.set({ x: GIVEN[i].x, y: GIVEN[i].y })} label="Two numbers to begin with" />
      <p className="ringacts">
        <button type="button" disabled={!more} onClick={() => more && own.set({ y: more })}>
          <i>y</i> times 1 + √2
        </button>
        <button type="button" disabled={!less} onClick={() => less && own.set({ y: less })}>
          <i>y</i> divided by 1 + √2
        </button>
      </p>
      <Say high="9em">
        {show === "unit" ? (
          <>
            <p className="big">{both ? "They differ only by a unit." : "They differ by more than a unit."}</p>
            <p>
              <i>N</i>(<i>x</i>) = {nx} and <i>N</i>(<i>y</i>) = {ny}.{" "}
              {!nx || !ny
                ? both
                  ? "Both are 0."
                  : "One of them is 0, and a unit times 0 is 0."
                : both
                  ? `Divide: ${Y} = ${wrap(X)} · ${wrap(text(there!))}, and N(${text(there!)}) = 1.`
                  : nx !== ny
                    ? "A unit has N = 1 and would not change this number."
                    : "This number is the same. But the quotient y : x is not one of our numbers."}
            </p>
            {(!more || !less) && <p>{!more && !less ? `Both buttons would lead to a number with a part beyond ${MOST}. Choose smaller parts to try moving a unit.` : `One of the buttons would lead to a number with a part beyond ${MOST}, so it is switched off.`}</p>}
            {both && !!nx && (more || less) && <p>Press {more && less ? "one of the two buttons" : "the other button"}. The number 1 + √2 is a unit, because (1 + √2)(√2 − 1) = 1. So y becomes another number, and it still differs from x only by a unit.</p>}
          </>
        ) : (
          <>
            <p className="big">{both ? "(x) = (y): one ideal, and no unit can be seen in it." : down ? "(y) lies in (x), and is smaller." : up ? "(x) lies in (y), and is smaller." : "Neither ideal lies in the other."}</p>
            <p>
              {both
                ? `Each of the two numbers is a multiple of the other${nx ? `, by ${text(there!)} and by ${text(back!)}` : ""}.`
                : down
                  ? ny
                    ? `Here x divides y: ${Y} = ${wrap(X)} · ${wrap(text(there!))}. The factor ${text(there!)} has N = ${ny / nx}, so it is not a unit.`
                    : "Every number divides 0. The ideal (0) lies in all others."
                  : up
                    ? nx
                      ? `Here y divides x: ${X} = ${wrap(Y)} · ${wrap(text(back!))}. The factor ${text(back!)} has N = ${nx / ny}, so it is not a unit.`
                      : "Every number divides 0. The ideal (0) lies in all others."
                    : "Neither number is a multiple of the other."}
            </p>
          </>
        )}
      </Say>
    </Up>
  );
}
