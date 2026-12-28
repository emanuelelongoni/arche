"use client";

import { Choose, Scrub, kept } from "../kit";
import { Within } from "../lin-det/parts";
import { Whole } from "../lin-nearest/parts";
import { Table } from "../lin-shared/parts";
import { Sheet } from "../lin-shared/sheet";
import { short } from "../lin-svd/short";

const GIVEN = [
  { name: "1", d: 100 },
  { name: "0.09", d: 9 },
  { name: "0.01", d: 1 },
  { name: "0", d: 0 },
  { name: "−0.25", d: -25 },
];
const own = kept({ d: 49 });

/** The matrix with rows 1, 1 and δ, 1: its two lines of eigenvectors become one when δ becomes 0. */
export default function OwnMerge() {
  const { d } = own.use();
  const w = Math.sqrt(Math.abs(d)) / 10;
  const angle = (2 * Math.atan(w) * 180) / Math.PI;
  return (
    <>
      <p>
        Pull the error: <Table of={[[1, 1], [<Scrub key="d" value={d} min={-100} max={100} px={5} label="The entry below the diagonal, in hundredths" show={(d) => short(d / 100)} on={(d) => own.set({ d })} />, 1]]} />. Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.d === d)} on={(i) => own.set({ d: GIVEN[i].d })} label="An error to begin with" />
      <div className="duo">
        <Sheet s={40} label={d > 0 ? `Two lines of eigenvectors with the angle ${short(angle, 1)}°` : d ? "No line of eigenvectors" : "One line of eigenvectors"}>
          <Within>
            {d >= 0 && <Whole d={[1, w]} s={40} kind="own-line" />}
            {d > 0 && <Whole d={[1, -w]} s={40} kind="perp-line" />}
          </Within>
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>{d > 0 ? `Eigenvalues ${short(1 + w)} and ${short(1 - w)}.` : d ? `Eigenvalues ${short(1)} + ${short(w)}i and ${short(1)} − ${short(w)}i.` : "The only eigenvalue is 1."}</p>
          <p className="big">{d > 0 ? `Two lines, ${short(angle, 1)}° apart.` : d ? "No line in the real plane." : "One line, and a block of size two."}</p>
          <p>
            {d > 0
              ? "Here is a basis of eigenvectors, and both blocks have size one. The smaller the error, the closer the two lines."
              : d
                ? "Over the complex numbers there are two lines of eigenvectors again, and both blocks have size one."
                : (
                  <>
                    Only here. Any other number at this place, however small, gives two different eigenvalues. An error of 10<sup>−16</sup> would move them by 10<sup>−8</sup>.
                  </>
                )}
          </p>
        </div>
      </div>
    </>
  );
}
