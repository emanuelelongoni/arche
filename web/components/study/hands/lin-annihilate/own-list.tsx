"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination, whole } from "../lin-shared/parts";
import { list, made } from "./rules";
import "../lin-shared/parts.css";

/** A list of the reader's own that follows the rule, made from e and Se, and from the powers of 3 and of 2. */
export default function OwnList() {
  const [[x, y], set] = useState([1, 4]);
  const { e, moved, three, two } = made(x, y);
  const pull = (i: number, name: string) => <Scrub value={[x, y][i]} min={-9} max={9} px={18} label={name} on={(v) => set(i ? [x, v] : [v, y])} />;
  const E = <i>e</i>;
  const S = <i>S</i>;
  return (
    <>
      <p>
        Your list begins with {pull(0, "The first number")}, {pull(1, "The second number")}. It goes on with {list(x, y, 7).slice(2).map(whole).join(", ")}, …
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p className="big">
          It is <Combination of={[{ c: q(e), v: E }, { c: q(moved), v: <>{S}{E}</> }]} />.
        </p>
        <p>
          In place <i>m</i> stands <Combination of={[{ c: q(three), v: <>{Math.abs(three) !== 1 && "· "}3<sup><i>m</i></sup></> }, { c: q(two), v: <>{Math.abs(two) !== 1 && "· "}2<sup><i>m</i></sup></> }]} />.
        </p>
        <p>
          {!x && !y
            ? "This is the list 0."
            : !three || !two
              ? `Moving it only multiplies it by ${three ? 3 : 2}. So from this list and its moved copies one does not reach the others.`
              : "Both powers occur in it. So this list and the same list moved once are a basis too: every other one can be made of them."}
        </p>
      </div>
    </>
  );
}
