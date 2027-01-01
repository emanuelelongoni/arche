"use client";

import { Mixed, Scrub, kept, signed } from "../kit";
import { Choose, Say, Up } from "../ring-shared/parts";

const own = kept({ a: -4, x: 1, y: 1 });
const GIVEN = [
  { name: "a = −4", a: -4, x: 1, y: 1 },
  { name: "a = −64", a: -64, x: 1, y: 0.5 },
  { name: "a = −3", a: -3, x: 1, y: 0.5 },
];

/** Is β, a square root of a, itself the square of some x + yβ? The reader tries to hit 0 and 1 at once. */
export default function OwnRoot() {
  const { a, x, y } = own.use();
  const [p, q] = [x * x + a * y * y, 2 * x * y];
  const hit = p === 0 && q === 1;
  const square = a >= 0 && Number.isInteger(Math.sqrt(a));
  const b = a < 0 ? (-a / 4) ** 0.25 : NaN;
  const can = Number.isInteger(b);
  return (
    <Up>
      <p>
        Let <i>β</i>² = <Scrub value={a} min={-70} max={10} px={9} label="The number a" on={(v) => own.set({ a: v })} />, and take the square of <Scrub value={x} min={-4} max={4} step={0.25} px={9} label="x" show={(v) => <Mixed v={v} />} on={(v) => own.set({ x: v })} /> + <Scrub value={y} min={-4} max={4} step={0.25} px={9} label="y" show={(v) => <Mixed v={v} />} on={(v) => own.set({ y: v })} /> <i>β</i>, with rational <i>x</i> and <i>y</i>. It should become <i>β</i>, that is 0 + 1<i>β</i>.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.x === x && g.y === y)} on={(i) => own.set({ a: GIVEN[i].a, x: GIVEN[i].x, y: GIVEN[i].y })} label="A number to begin with" />
      <Say high="8.5em">
        <p className="big">
          Its square is <Mixed v={p} /> + <Mixed v={q} /> <i>β</i>.
        </p>
        {square ? (
          <p>But {a} is a square, so β is a rational number, and it generates no larger field. The question is for other a.</p>
        ) : hit ? (
          <p>You have found it: β is a square in the field that it generates. And {signed(a)} = −4 · {Math.abs(x)}⁴.</p>
        ) : (
          <>
            <p>{q === 1 ? "The second number is right, and the first one is not 0." : p === 0 && x ? "The first number is right, and the second one is not 1." : p === 0 ? "This is the square of 0." : "Neither number is right yet."}</p>
            <p>
              {can
                ? "For this a both can be right at once. Pull x and y."
                : a > 0
                  ? "Here x² and ay² are not negative, and their sum is 0 only for x = y = 0. So you will not find it."
                  : `For this a you can put one of them right, but never both: that needs a = −4x⁴ with a rational x.`}
            </p>
          </>
        )}
      </Say>
    </Up>
  );
}
