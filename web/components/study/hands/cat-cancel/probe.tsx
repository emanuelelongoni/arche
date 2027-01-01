"use client";

import { useState } from "react";
import { Choose, kept } from "../kit";
import { Layers } from "../set-maps/layers";
import { injective, surjective, upTo } from "../set-maps/maps";
import { listed } from "../set-maps/words";

const LETTERS = "abcd";
const GIVEN = [
  { name: "merges and misses", f: [0, 1, 1, 3] },
  { name: "one-to-one and onto", f: [1, 0, 3, 2] },
  { name: "everything to 2", f: [1, 1, 1, 1] },
];
/** The reader's own map from a, b, c, d to 1, 2, 3, 4, the same for both tests. */
const own = kept<{ f: number[] }>({ f: GIVEN[0].f });
const goes = (f: number[]) => (i: number) => `${LETTERS[i]}, goes to ${f[i] + 1}`;
const Given = ({ f }: { f: number[] }) => <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.f.join() === f.join())} on={(i) => own.set({ f: GIVEN[i].f })} label="A map to begin with" />;

function Arms() {
  const { f } = own.use();
  const [[u, v], set] = useState([1, 3]);
  const [p, q] = [f[u], f[v]];
  const next = (i: number) => set(i ? [u, (v + 1) % 4] : [(u + 1) % 4, v]);
  return (
    <>
      <p>
        A set with one element, and two maps u and v from it into A. Press <i>u</i> or <i>v</i> to let it point elsewhere. Can you find two that differ before f and agree after it?
      </p>
      <Given f={f} />
      <div className="duo">
        <Layers
          label="Two arms into A, and then your map f"
          drop={150}
          left={40}
          pull={1}
          send={(i, y) => own.set({ f: f.map((o, j) => (j === i ? y : o)) })}
          rows={[
            { names: ["u", "v"], tone: (i) => (i ? "b" : "a"), press: next, says: (i) => `${"uv"[i]}, points to ${LETTERS[i ? v : u]}` },
            { names: [...LETTERS], title: "A", tone: (i) => (i === u && i === v ? "ab" : i === u ? "a" : i === v ? "b" : undefined), says: goes(f) },
            { names: ["1", "2", "3", "4"], title: "B", tone: (y) => (y === p && y === q ? "ab" : y === p ? "a" : y === q ? "b" : undefined) },
          ]}
          steps={[{ f: [u, v], on: () => true }, { f, on: (i) => i === u || i === v }]}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{u === v ? "u and v are the same map." : p === q ? "Different before, the same after." : "Different before, and still different after."}</p>
          <p>
            {u === v
              ? "So of course they agree after f. This says nothing against f."
              : p === q
                ? `u points to ${LETTERS[u]} and v to ${LETTERS[v]}, and f sends both to ${p + 1}. So f cannot be cancelled: it is not monic.`
                : injective(f, 4)
                  ? "With this f you will not find a pair: it is one-to-one, and so it is monic."
                  : "But your f is not one-to-one. There is a pair that agrees after it."}
          </p>
          <p className="lab">You can pull a, b, c and d too.</p>
        </div>
      </div>
    </>
  );
}

function Paint() {
  const { f } = own.use();
  const [gold, set] = useState([false, true, false, false]);
  const seen = upTo(4).filter((x) => gold[f[x]]);
  const hidden = upTo(4).filter((y) => gold[y] && !f.includes(y));
  const missed = upTo(4).filter((y) => !f.includes(y));
  const tone = (g: boolean) => (g ? "gold" : "blue");
  return (
    <>
      <p>The first painting of B is all blue. Make the second one: press the points of B. Can you make it different, and yet so that nobody in A notices?</p>
      <Given f={f} />
      <div className="duo">
        <Layers
          label="Your map f, and the second painting of B"
          left={40}
          send={(i, y) => own.set({ f: f.map((o, j) => (j === i ? y : o)) })}
          rows={[
            { names: [...LETTERS], title: "A", tone: (x) => tone(gold[f[x]]), says: (i) => `${goes(f)(i)}, sees ${tone(gold[f[i]])}` },
            { names: ["1", "2", "3", "4"], title: "B", tone: (y) => tone(gold[y]), press: (y) => set(gold.map((g, i) => (i === y ? !g : g))), says: (y) => `${y + 1}, painted ${tone(gold[y])}` },
          ]}
          steps={[{ f, on: (x) => gold[f[x]] }]}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{!gold.includes(true) ? "This is the first painting again." : seen.length ? "Somebody notices." : "Nobody notices."}</p>
          <p>
            {!gold.includes(true)
              ? "Paint something gold."
              : seen.length
                ? `${listed(seen.map((x) => LETTERS[x]))} ${seen.length === 1 ? "arrives" : "arrive"} at gold, where the first painting is blue. ${missed.length ? `But at ${listed(missed.map((y) => y + 1))} nothing arrives.` : "With this f somebody will always notice: it reaches every point, and so it is epic."}`
                : `Gold is only at ${listed(hidden.map((y) => y + 1))}, and nothing arrives there. The two paintings differ and agree after f: it is not epic.`}
          </p>
          <p className="lab">{surjective(f, 4) ? "You can still pull a, b, c and d, and change f." : "You can pull a, b, c and d too."}</p>
        </div>
      </div>
    </>
  );
}

/** One map of the reader's own, tested by arrows only: by two arms before it (`mono`), and by two paintings after it (`epi`). */
export default function Probe({ show = "mono" }: { show?: "mono" | "epi" }) {
  return show === "mono" ? <Arms /> : <Paint />;
}
