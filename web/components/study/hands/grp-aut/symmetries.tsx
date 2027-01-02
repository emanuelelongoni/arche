"use client";

import { A4, C5, C6, D4, innerCount, inside, inverted, Q8, S3, V4 } from "./autos";
import { Images, Pick } from "./row";

/** All symmetries of a small group, one after the other, and which of them are conjugations. */
export default function Symmetries() {
  return (
    <Pick first={2} groups={[V4, C5, C6, S3, D4, Q8, A4]}>
      {(g, f, many) => {
        const by = inside(g, f);
        const still = f.every((y, x) => x === y);
        return (
          <>
            <Images g={g} f={f} on={(x) => f[x] !== x} />
            <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
              <p>
                {still ? "Nothing changes. " : ""}
                {by.length ? `It is conjugation by ${by.length === g.names.length ? "every element" : by.map((a) => g.names[a]).join(" and by ")}.` : "It is no conjugation by an element of the group."}
                {!still && inverted(g, f).every(Boolean) && " It turns every element into its inverse."}
              </p>
              <p>
                {many} symmetries in all. {innerCount(g) === 1 ? "Only the first is a conjugation." : innerCount(g) === many ? "All are conjugations." : `${innerCount(g)} of them are conjugations.`}
              </p>
            </div>
          </>
        );
      }}
    </Pick>
  );
}
