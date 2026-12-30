"use client";

import { C5, C6, C8, D4, inverted, Q8, S3 } from "./autos";
import { Images, Pick } from "./row";

/** Which elements does a symmetry turn into their inverses, and is it more than three quarters? */
export default function Inverted() {
  return (
    <Pick groups={[D4, S3, Q8, C5, C6, C8]}>
      {(g, f) => {
        const on = inverted(g, f);
        const n = g.names.length;
        const m = on.filter(Boolean).length;
        return (
          <>
            <Images g={g} f={f} on={(x) => on[x]} />
            <div className="quarter" aria-hidden="true">
              <i style={{ width: `${(100 * m) / n}%` }} />
              <b />
            </div>
            <div className="duo__say" aria-live="polite" style={{ "--say": "5em" } as React.CSSProperties}>
              <p>
                {m} of {n} elements are turned into their inverses. {m === n ? "That is all of them." : 4 * m === 3 * n ? "That is exactly three quarters." : "That is less than three quarters."}
              </p>
            </div>
          </>
        );
      }}
    </Pick>
  );
}
