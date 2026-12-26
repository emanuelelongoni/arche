"use client";

import { useState } from "react";

export type Meaning = "all" | "only";
/** One picture: how many circles and squares are red or blue. */
export interface Scene {
  redCircles: number;
  blueCircles: number;
  redSquares: number;
  blueSquares: number;
}
export interface GleebState {
  /** Which word the reader is taught. It is drawn by chance at the start. */
  meaning?: Meaning;
}
export const GLEEB: GleebState = {};

/** "not all": some circle is not red. "not only": something red is not a circle. */
export const holds = (meaning: Meaning, s: Scene) => (meaning === "all" ? s.blueCircles > 0 : s.redSquares > 0);

const LEARN = 16;
const TEST = 8;

function shuffled<T>(list: T[]) {
  const out = [...list];
  for (let i = out.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [out[i], out[j]] = [out[j], out[i]];
  }
  return out;
}

/** Pictures of all four types in equal number: with or without a blue circle, with or without a red square. There is always a red circle. */
export function scenes(count: number): Scene[] {
  const some = (most: number) => 1 + Math.floor(Math.random() * most);
  const out: Scene[] = [];
  for (let i = 0; i < count; i++) {
    const blueCircles = i % 2 ? some(3) : 0;
    const redSquares = Math.floor(i / 2) % 2 ? some(3) : 0;
    out.push({ redCircles: some(3), blueCircles, redSquares, blueSquares: some(3) });
  }
  return shuffled(out);
}

/** The shapes of a picture on a grid of twelve places, in an order that stays the same while the picture is shown. */
function laid(scene: Scene) {
  const shapes = [
    ...Array.from({ length: scene.redCircles }, () => ({ round: true, red: true })),
    ...Array.from({ length: scene.blueCircles }, () => ({ round: true, red: false })),
    ...Array.from({ length: scene.redSquares }, () => ({ round: false, red: true })),
    ...Array.from({ length: scene.blueSquares }, () => ({ round: false, red: false })),
  ];
  const at = shuffled(Array.from({ length: 12 }, (_, i) => i));
  return shapes.map((s, i) => ({ ...s, x: 34 + (at[i] % 4) * 52, y: 28 + Math.floor(at[i] / 4) * 44 }));
}

interface Run {
  meaning: Meaning;
  pictures: { scene: Scene; shapes: ReturnType<typeof laid> }[];
}
const start = (meaning: Meaning): Run => ({ meaning, pictures: [...scenes(LEARN), ...scenes(TEST)].map((scene) => ({ scene, shapes: laid(scene) })) });
const words = { all: "Not all of the circles are red", only: "Not only circles are red" };

/** Learn an invented word by examples, as in the experiments on conservative words. Nothing leaves the page. */
export function Gleeb({ state, onChange }: { state?: GleebState; onChange?: (s: GleebState) => void }) {
  const [run, setRun] = useState<Run | null>(null);
  const [answers, setAnswers] = useState<boolean[]>([]);
  const [told, setTold] = useState(false);
  const [shown, setShown] = useState(false);
  const begin = (meaning: Meaning) => {
    setRun(start(meaning));
    setAnswers([]);
    setTold(false);
    setShown(false);
    onChange?.({ meaning });
  };

  if (!run)
    return (
      <div className="gleeb" data-study="">
        <p>
          {LEARN} pictures to learn from, then {TEST} without help. It takes about three minutes. Your answers stay on this page.
        </p>
        <button type="button" className="gleeb__go" onClick={() => begin(state?.meaning ?? (Math.random() < 0.5 ? "all" : "only"))}>
          Begin
        </button>
      </div>
    );

  const n = answers.length;
  const total = LEARN + TEST;
  if (n === total && !told) {
    const right = answers.slice(LEARN).filter(Boolean).length;
    return (
      <div className="gleeb" data-study="">
        <p aria-live="polite">
          In the last {TEST} pictures you were right {right} times. Somebody who only guesses is right {TEST / 2} times on average.
        </p>
        {shown ? (
          <>
            <p>
              The sentence meant: <b>{words[run.meaning]}.</b>
            </p>
            <button type="button" className="gleeb__go" onClick={() => begin(run.meaning === "all" ? "only" : "all")}>
              Learn the other word
            </button>
          </>
        ) : (
          <>
            <p>Before you ask for the meaning, write down what you think it is.</p>
            <button type="button" className="gleeb__go" onClick={() => setShown(true)}>
              Tell me the meaning
            </button>
          </>
        )}
      </div>
    );
  }

  // While an answer is being told, the picture that it belongs to stays.
  const at = told ? n - 1 : n;
  const { scene, shapes } = run.pictures[at];
  const truth = holds(run.meaning, scene);
  const answer = (said: boolean) => {
    setAnswers([...answers, said === truth]);
    setTold(at < LEARN);
  };
  const seen = `${scene.redCircles} red and ${scene.blueCircles} blue circles, ${scene.redSquares} red and ${scene.blueSquares} blue squares`;
  return (
    <div className="gleeb" data-study="">
      <p className="gleeb__count">{at < LEARN ? `Learning, ${at + 1} of ${LEARN}` : `On your own, ${at - LEARN + 1} of ${TEST}`}</p>
      <svg className="gleeb__scene" viewBox="0 0 224 144" role="img" aria-label={seen}>
        {shapes.map((s, i) =>
          s.round ? <circle key={i} data-red={s.red || undefined} cx={s.x} cy={s.y} r="14" /> : <rect key={i} data-red={s.red || undefined} x={s.x - 13} y={s.y - 13} width="26" height="26" />,
        )}
      </svg>
      <p className="gleeb__sentence">Gleeb of the circles are red.</p>
      {told ? (
        <div className="gleeb__row">
          <p aria-live="polite">
            {answers[at] ? "Right. " : "No. "}
            {truth ? "Here the sentence is true." : "Here the sentence is false."}
          </p>
          <button type="button" className="gleeb__go" onClick={() => setTold(false)} autoFocus>
            {n === LEARN ? "On your own now" : "Next"}
          </button>
        </div>
      ) : (
        <div className="gleeb__row">
          <button type="button" onClick={() => answer(true)}>
            True
          </button>
          <button type="button" onClick={() => answer(false)}>
            False
          </button>
        </div>
      )}
    </div>
  );
}
