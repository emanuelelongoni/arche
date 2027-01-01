"use client";

import { useRef } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { Triple } from "../lin-shared/parts";
import { area, det, send, type Map2 } from "./areas";
import { Slab, Within, say } from "./parts";
import "./own-factor.css";

const GIVEN: { name: string; m: Map2 }[] = [
  { name: "the example", m: { a: 3, b: 2, c: 1, d: 3 } },
  { name: "a mirror", m: { a: 0, b: 1, c: 1, d: 0 } },
  { name: "a shear", m: { a: 1, b: 2, c: 0, d: 1 } },
  { name: "all onto one line", m: { a: 2, b: 1, c: 2, d: 1 } },
];
/** The reader's own map, and their own parallelogram. */
const own = kept<{ m: Map2; v: P2; w: P2 }>({ m: GIVEN[0].m, v: [2, 1], w: [-1, 1] });
const par = (n: number) => (n < 0 ? `(${signed(n)})` : `${n}`);
const times = (n: number) => (n === 1 ? "once" : `${signed(n)} times`);

/** A map and a parallelogram of the reader's own: the map applied to both sides (`all`), or to one side at a time (`one`). */
export default function OwnFactor({ show = "all" }: { show?: "all" | "one" }) {
  const { m, v, w } = own.use();
  const [before, after] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const [tv, tw] = [send(m, v), send(m, w)];
  const [D, delta, trace] = [area(v, w), det(m), m.a + m.d];
  const [S, Z] = [48, 17];
  const entry = (k: keyof Map2, label: string) => <Scrub value={m[k]} min={-3} max={3} px={18} label={label} on={(n) => own.set({ m: { ...m, [k]: n } })} />;
  const [one, two] = [area(tv, w), area(v, tw)];
  return (
    <>
      <div className="mapline">
        <span>
          <i>T</i> =
        </span>
        <span className="mapline__m">
          {entry("a", "Entry in row 1, column 1")}
          {entry("b", "Entry in row 1, column 2")}
          {entry("c", "Entry in row 2, column 1")}
          {entry("d", "Entry in row 2, column 2")}
        </span>
        <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => (Object.keys(g.m) as (keyof Map2)[]).every((k) => g.m[k] === m[k]))} on={(i) => own.set({ m: GIVEN[i].m })} label="A map to begin with" />
      </div>
      <div className="duo duo--even">
        <Sheet svg={before} s={S} label={`Before: a parallelogram with the area ${D}`}>
          <Within>
            <Slab v={v} w={w} s={S} kind="a" />
          </Within>
          <Arrow v={v} s={S} kind="a" />
          <Arrow v={w} s={S} kind="b" />
          <Name v={v} s={S}>
            v
          </Name>
          <Name v={w} s={S}>
            w
          </Name>
          <Tip svg={before} v={v} s={S} kind="a" name="The vector v" most={2} on={(v) => own.set({ v })} />
          <Tip svg={before} v={w} s={S} kind="b" name="The vector w" most={2} on={(w) => own.set({ w })} />
        </Sheet>
        {show === "all" ? (
          <Sheet svg={after} s={Z} label={`After: a parallelogram with the area ${area(tv, tw)}`}>
            <Within>
              <Slab v={tv} w={tw} s={Z} kind="a" />
            </Within>
            <Arrow v={tv} s={Z} kind="a" />
            <Arrow v={tw} s={Z} kind="b" />
            <Name v={tv} s={Z}>
              Tv
            </Name>
            <Name v={tw} s={Z}>
              Tw
            </Name>
          </Sheet>
        ) : (
          <Sheet svg={after} s={Z} label={`The parallelograms with one side changed, with the areas ${one} and ${two}`}>
            <Within>
              <Slab v={tv} w={w} s={Z} kind="a" />
              <Slab v={v} w={tw} s={Z} kind="b" />
            </Within>
            <Arrow v={tv} s={Z} kind="a" />
            <Arrow v={tw} s={Z} kind="b" />
            <Name v={tv} s={Z}>
              Tv
            </Name>
            <Name v={tw} s={Z}>
              Tw
            </Name>
          </Sheet>
        )}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": show === "all" ? "7.5em" : "9em" } as React.CSSProperties}>
        {show === "all" ? (
          <>
            <p className="big">
              The area {signed(D)} becomes {signed(area(tv, tw))}
              {D ? `: ${times(delta)} the old one.` : "."}
            </p>
            <p>
              {say(!D
                ? `A flat parallelogram stays flat. It cannot tell the factor. Pull one of the tips away from the line of the other.`
                : delta
                  ? `Now pull *v* or *w*. The two areas change, and the factor does not.${delta < 0 ? " It is negative: *T* turns the plane over, so every sign changes." : ""}`
                  : `So will every other one: the images of all vectors lie ${Object.values(m).some(Boolean) ? "on one line" : "in one point"}.`)}{" "}
              One square of the net is 1 on both sheets.
            </p>
          </>
        ) : (
          <>
            <p>
              The green one has the sides <i>Tv</i> = <Triple v={tv} /> and <i>w</i>, and the area {signed(one)}. The other one has the sides <i>v</i> and <i>Tw</i> = <Triple v={tw} />, and the area {signed(two)}.
            </p>
            <p className="big">
              Together {signed(one + two)}
              {D ? ` = ${signed(trace)} · ${par(D)}.` : say(". Your *v* and *w* lie on one line, and the two cancel.")}
            </p>
            <p>
              {D ? say("Pull *v* or *w*: each of the two areas goes its own way, but the sum stays the same multiple") : "In all other cases the sum is the same multiple"} of the area of <i>v</i> and <i>w</i>. It is the sum of the diagonal, {signed(m.a)} + {par(m.d)} = {signed(trace)}.
              {D !== 0 && one === two ? " Here the two happen to be equal." : ""}
            </p>
          </>
        )}
      </div>
    </>
  );
}
