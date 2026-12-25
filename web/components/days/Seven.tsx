"use client";

import { useState } from "react";
import { culprit, odd, withChecks } from "../../lib/days/seven";

const CENTRES = [
  [80, 75],
  [120, 75],
  [100, 110],
];
const LAMPS = [
  [100, 87],
  [100, 50],
  [69, 102],
  [131, 102],
  [55, 61],
  [145, 61],
  [100, 140],
];
const flip = (lamps: number[], i: number) => lamps.map((on, j) => (i === j ? 1 - on : on));

/** Write four lamps, let one of the seven be switched, and see how the circles name it. */
export function Seven() {
  const [lamps, set] = useState(() => withChecks([1, 0, 1, 1]));
  const [step, go] = useState<"write" | "disturb" | "found">("write");
  const wrong = odd(lamps);
  const found = step === "found" ? culprit(lamps) : null;
  const press = (i: number) => {
    if (step === "write") set(withChecks(flip(lamps, i)));
    else {
      set(flip(lamps, i));
      go("found");
    }
  };
  return (
    <figure className="seven">
      <svg viewBox="26 20 148 146" role="group" aria-label="Seven lamps in three circles">
        {CENTRES.map(([x, y], i) => (
          <circle key={i} cx={x} cy={y} r="48" className={wrong[i] ? "is-odd" : ""} />
        ))}
        {LAMPS.map(([x, y], i) => {
          const still = step === "found" || (step === "write" && i > 3);
          return (
            <g
              key={i}
              role="button"
              tabIndex={still ? -1 : 0}
              aria-disabled={still}
              aria-pressed={!!lamps[i]}
              aria-label={`Lamp ${i + 1}, ${lamps[i] ? "lit" : "dark"}`}
              className={`${lamps[i] ? "is-lit" : ""} ${found === i ? "is-found" : ""}`}
              onClick={() => !still && press(i)}
              onKeyDown={(e) => {
                if (still || (e.key !== "Enter" && e.key !== " ")) return;
                e.preventDefault();
                press(i);
              }}
            >
              <circle cx={x} cy={y} r="13" className="seven__reach" />
              <circle cx={x} cy={y} r="8.5" />
              {found === i && <circle cx={x} cy={y} r="13" className="seven__ring" />}
            </g>
          );
        })}
      </svg>
      <figcaption>
        <p role="status">
          {step === "write"
            ? "Switch the four lamps in the middle as you like. They are your message. The three outer ones follow, so that each circle holds an even number of lights."
            : step === "disturb"
              ? "Now do some damage. Switch any one of the seven lamps."
              : `It was the lamp with the ring. It lies in ${["", "the one circle that is", "the two circles that are", "all three circles, and all three are"][wrong.filter(Boolean).length]} now odd, and no other lamp lies in exactly ${wrong.filter(Boolean).length > 1 ? "these" : "this one"}.`}
        </p>
        {step === "write" && (
          <button type="button" onClick={() => go("disturb")}>
            The message is written
          </button>
        )}
        {step === "found" && (
          <button
            type="button"
            onClick={() => {
              if (found !== null) set(flip(lamps, found));
              go("disturb");
            }}
          >
            Put it right, and try another
          </button>
        )}
        {step !== "write" && (
          <button
            type="button"
            onClick={() => {
              set(withChecks(step === "found" && found !== null ? flip(lamps, found) : lamps));
              go("write");
            }}
          >
            Write another message
          </button>
        )}
      </figcaption>
    </figure>
  );
}
