"use client";

import Link from "next/link";
import { useState } from "react";
import { GROWTH, PER_TEN, exactWait } from "../../../../lib/lab/book";
import { Bench } from "../../../lab/Bench";

/** The bench of the lab in a reading: about the middle axis only, and each wait is answered in the words of the text. */
export default function SpinningBook() {
  const [last, setLast] = useState<{ nudge: number; wait: number } | null>(null);
  return (
    <Bench axes={false} onWait={(nudge, wait) => setLast({ nudge, wait })}>
      <p className="rig__say">
        {last === null ? (
          <>Let the book go, and press each time the red end of the pin has swung to the other side. Then try a nudge ten times smaller.</>
        ) : (
          <>
            You measured {last.wait.toFixed(2)} s from a nudge of {last.nudge}°. The calculation says {exactWait(last.nudge).toFixed(2)} s. For this book <i>λ</i> is {GROWTH.toFixed(2)} per second, and a nudge ten times smaller costs about {PER_TEN.toFixed(1)} s more, on the way out and on the way back together.
          </>
        )}
      </p>
      <p className="rig__say">
        <Link href="/lab/spinning-book">Find the law yourself, in the lab</Link>
      </p>
    </Bench>
  );
}
