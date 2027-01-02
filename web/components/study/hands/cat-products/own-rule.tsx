"use client";

import { Fragment, useState } from "react";
import { Choose } from "../kit";
import { DARK, GAME, changed, failing, fails, press, type Rule } from "./lamps";
import "./lamps.css";

const NAMES = ["r", "p", "s", ""];
const GIVEN: { name: string; rule: Rule }[] = [
  { name: "rock, paper, scissors", rule: GAME },
  { name: "the first wins", rule: [0, 1, 2, 0, 1, 2, 0, 1, 2] },
  { name: "the last wins", rule: [0, 0, 0, 1, 1, 1, 2, 2, 2] },
  { name: "thirds of a turn", rule: [0, 1, 2, 1, 2, 0, 2, 0, 1] },
];
const Bulb = ({ s }: { s: number }) => (
  <b className="bulb" data-lit={s} role="img" aria-label={s === DARK ? "dark" : NAMES[s]}>
    {NAMES[s]}
  </b>
);

/** A rule for three buttons, and the lamp that it builds: a state is what has been done so far. Three presses test it. */
export default function OwnRule() {
  const [rule, set] = useState<Rule>(GAME);
  const [three, put] = useState([1, 2, 0]);
  const bad = failing(rule);
  const [f, g, h] = three;
  const both = press(rule, h, g);
  const [one, two] = [press(rule, h, press(rule, g, f)), press(rule, both, f)];
  const k = changed(rule);
  return (
    <>
      <p>The place in row g and column f names the button that does the work of first f, then g. Press a place to change it. The rule builds its lamp, with the states dark, r, p and s. Can you repair the game, with as few changes as possible?</p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.rule.join() === rule.join())} on={(i) => set(GIVEN[i].rule)} label="A rule to begin with" />
      <div className="duo">
        <div className="lampwork lampwork--rule">
          <span>g ∘ f</span>
          {[0, 1, 2].map((x) => (
            <span key={x}>f = {NAMES[x]}</span>
          ))}
          {[0, 1, 2].map((y) => (
            <Fragment key={y}>
              <span>g = {NAMES[y]}</span>
              {[0, 1, 2].map((x) => (
                <button key={x} type="button" aria-label={`first ${NAMES[x]}, then ${NAMES[y]}: ${NAMES[rule[3 * y + x]]}`} onClick={() => set(rule.map((v, i) => (i === 3 * y + x ? (v + 1) % 3 : v)))}>
                  <Bulb s={rule[3 * y + x]} />
                </button>
              ))}
            </Fragment>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "20em" } as React.CSSProperties}>
          <div className="presses">
            <span>Three presses:</span>
            {three.map((b, i) => (
              <button key={i} type="button" aria-label={`press ${i + 1} is ${NAMES[b]}`} onClick={() => put(three.map((v, j) => (j === i ? (v + 1) % 3 : v)))}>
                {NAMES[b]}
              </button>
            ))}
          </div>
          <span className="lab">one after another</span>
          <div className="pressed">
            <Bulb s={DARK} />
            {three.map((b, i) => (
              <Fragment key={i}>
                <i>{NAMES[b]} →</i>
                <Bulb s={three.slice(0, i + 1).reduce((s, x) => press(rule, x, s), DARK)} />
              </Fragment>
            ))}
          </div>
          <span className="lab">
            the last two replaced: {NAMES[h]} ∘ {NAMES[g]} = {NAMES[both]}
          </span>
          <div className="pressed">
            <Bulb s={DARK} />
            <i>{NAMES[f]} →</i>
            <Bulb s={f} />
            <i>{NAMES[both]} →</i>
            <Bulb s={two} />
          </div>
          {bad.length ? (
            <>
              <p className="big">No lamp with three different buttons carries out this rule.</p>
              <p>
                {fails(rule, three) ? `These three presses end in ${NAMES[one]} or in ${NAMES[two]}.` : "These three presses agree. Others do not."} Of the 27 ways to press three buttons, {bad.length} {bad.length === 1 ? "goes" : "go"} wrong.{" "}
                {!fails(rule, three) && (
                  <button type="button" className="drill__link" onClick={() => put(bad[0])}>
                    Show one
                  </button>
                )}
              </p>
            </>
          ) : (
            <>
              <p className="big">This lamp carries out the rule.</p>
              <p>
                All 27 ways to press three buttons agree. {k === 0 ? "" : k === 2 ? "You are two changes away from the game, and one change is never enough." : `The rule differs from the game in ${k} places.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
