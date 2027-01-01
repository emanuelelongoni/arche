"use client";

import { useState } from "react";
import { Choose, kept } from "../kit";
import { Layers } from "./layers";
import { injective, surjective, upTo } from "./maps";
import { image, preimage } from "./sets";
import { braces, listed, toggled } from "./words";

const FROM = ["−2", "−1", "0", "1", "2"];
const TO = ["0", "1", "2", "3", "4"];
const GIVEN = [
  { name: "the square", f: [4, 1, 0, 1, 4] },
  { name: "add 2", f: [0, 1, 2, 3, 4] },
  { name: "add 2, but stop at 3", f: [0, 1, 2, 3, 3] },
  { name: "always 1", f: [1, 1, 1, 1, 1] },
];
/** The reader's own map from −2, …, 2 to 0, …, 4, the same in both parts. */
const own = kept<{ f: number[] }>({ f: GIVEN[0].f });
const xs = (A: number[]) => braces(A.map((x) => FROM[x]));
const ys = (B: number[]) => braces(B.map((y) => TO[y]));
const both = (A: number[], B: number[]) => A.filter((x) => B.includes(x));

function Given({ f }: { f: number[] }) {
  return <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.f.join() === f.join())} on={(i) => own.set({ f: GIVEN[i].f })} label="A map to begin with" />;
}
const goes = (f: number[]) => (i: number) => `${FROM[i]}, goes to ${TO[f[i]]}`;
const send = (f: number[]) => (i: number, y: number) => own.set({ f: f.map((v, j) => (j === i ? y : v)) });

function Meet() {
  const { f } = own.use();
  // 0: in neither, 1: in A, 2: in A′, 3: in both.
  const [mark, set] = useState([1, 1, 0, 2, 2]);
  const [A, B] = [1, 2].map((bit) => upTo(5).filter((x) => mark[x] & bit));
  const [fA, fB] = [image(f, A), image(f, B)];
  const [of, meet] = [image(f, both(A, B)), both(fA, fB)];
  const extra = meet.find((y) => !of.includes(y));
  const tone = (k: number) => ([undefined, "a", "b", "ab"] as const)[k];
  return (
    <>
      <p>Press a point above to put it into A, into A′, into both, or into neither. Pull it to change where it goes.</p>
      <Given f={f} />
      <div className="duo">
        <Layers
          label="The map, with A and A′ above and their images below"
          send={send(f)}
          rows={[
            { names: FROM, tone: (i) => tone(mark[i]), press: (i) => set(mark.map((k, j) => (j === i ? (k + 1) % 4 : k))), says: (i) => `${goes(f)(i)}, in ${["neither set", "A", "A′", "both sets"][mark[i]]}` },
            { names: TO, tone: (y) => tone(+fA.includes(y) + 2 * +fB.includes(y)) ?? "off" },
          ]}
          steps={[{ f, on: (i) => mark[i] > 0 }]}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="lab">
            green: A = {xs(A)}, orange: A′ = {xs(B)}
          </p>
          <p>
            f(A ∩ A′) = {ys(of)}
            <br />
            f(A) ∩ f(A′) = {ys(meet)}
          </p>
          <p className="big">{extra === undefined ? "The same." : "Not the same."}</p>
          <p>
            {extra !== undefined
              ? `For ${TO[extra]} one search ends at ${FROM[A.find((x) => f[x] === extra)!]} in A, the other at ${FROM[B.find((x) => f[x] === extra)!]} in A′. No point of both sets goes there.`
              : injective(f, 5)
                ? "Your map is injective. Two searches for one value must end at the same point, so you may mark what you like."
                : "But your map is not injective. So A and A′ can be marked in such a way that the two sets differ."}
          </p>
        </div>
      </div>
    </>
  );
}

function Round() {
  const { f } = own.use();
  const [below, turn] = useState(0);
  const [A, setA] = useState([4]);
  const [B, setB] = useState([0, 3, 4]);
  const there = below ? preimage(f, B) : image(f, A);
  const back = below ? image(f, there) : preimage(f, there);
  const other = below ? B.filter((y) => !back.includes(y)) : back.filter((x) => !A.includes(x));
  return (
    <>
      <p>{below ? "Press points below to choose B." : "Press points above to choose A."} Pull a point above to change where it goes.</p>
      <div>
        <Choose names={["begin above, with A", "begin below, with B"]} at={below} on={turn} label="Where to begin" />
      </div>
      <Given f={f} />
      <div className="duo">
        <Layers
          label="The map, and what comes back"
          send={send(f)}
          rows={[
            {
              names: FROM,
              tone: (x) => (below ? (there.includes(x) ? "a" : undefined) : A.includes(x) ? "a" : back.includes(x) ? "new" : undefined),
              press: below ? undefined : (x) => setA(toggled(A, x)),
              says: (x) => `${goes(f)(x)}${below ? "" : A.includes(x) ? ", in A" : ", not in A"}`,
            },
            {
              names: TO,
              tone: (y) => (below ? (back.includes(y) ? "a" : B.includes(y) ? "new" : "off") : there.includes(y) ? "a" : "off"),
              press: below ? (y) => setB(toggled(B, y)) : undefined,
              says: (y) => `${TO[y]}, ${B.includes(y) ? "in B" : "not in B"}`,
            },
          ]}
          steps={[{ f, on: (x) => (below ? there : back).includes(x) }]}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            {below ? ys(B) : xs(A)} → {below ? xs(there) : ys(there)} → {below ? ys(back) : xs(back)}
          </p>
          {below ? (
            <p>{other.length ? `Lost: ${listed(other.map((y) => TO[y]))}. Nothing goes there.` : surjective(f, 5) ? "Nothing is lost, and with your map nothing ever is: every point below is a value." : "Nothing is lost this time. A point of B that is not a value would be."}</p>
          ) : (
            <p>
              {other.length
                ? `Brought along: ${listed(other.map((x) => FROM[x]))}. The map cannot tell ${other.length === 1 ? "it" : "them"} from points of A.`
                : injective(f, 5)
                  ? "Nothing is brought along, and with your map nothing ever is: it is injective."
                  : "Nothing is brought along this time. A contains, with each point, all that the map cannot tell from it."}
            </p>
          )}
          <p>{other.length ? "Begin again with what came back, and it stays as it is." : "Another round changes nothing either."}</p>
        </div>
      </div>
    </>
  );
}

/** Two sets carried forwards (`meet`), and one set carried there and back (`round`), by a map of the reader's own. */
export default function Subsets({ show = "meet" }: { show?: "meet" | "round" }) {
  return show === "meet" ? <Meet /> : <Round />;
}
