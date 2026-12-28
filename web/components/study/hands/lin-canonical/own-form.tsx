"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { Table } from "../lin-shared/parts";
import { blocks, jordan } from "./forms";
import "./own-form.css";

const GIVEN = [
  { name: "two ones", A: [[2, 1, 0], [0, 2, 1], [0, 0, 2]] },
  { name: "in one row", A: [[2, 1, 1], [0, 2, 0], [0, 0, 2]] },
  { name: "large numbers", A: [[1, 5, -7], [0, 1, 4], [0, 0, 3]] },
  { name: "three numbers", A: [[1, 6, 6], [0, 2, 6], [0, 0, 3]] },
];
const own = kept({ A: GIVEN[2].A });

/** A triangular matrix of the reader's own, its ranks and its Jordan form. */
export default function OwnForm() {
  const { A } = own.use();
  const of = blocks(A);
  const J = jordan(of);
  const count = of.flatMap((b) => b.sizes).length;
  const cell = (i: number, j: number) =>
    j < i ? (
      0
    ) : (
      <Scrub key={j} value={A[i][j]} min={-9} max={9} px={18} label={`Row ${i + 1}, column ${j + 1}`} on={(n) => own.set({ A: A.map((r, k) => r.map((x, l) => (k === i && l === j ? n : x))) })} />
    );
  return (
    <>
      <p>Six numbers of your own, with 0 below the diagonal. Or take</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.A.join() === A.join())} on={(i) => own.set({ A: GIVEN[i].A })} label="A matrix to begin with" />
      <div className="duo">
        <div className="jordans">
          <p>
            <i>A</i> = <Table of={[0, 1, 2].map((i) => [0, 1, 2].map((j) => cell(i, j)))} />
          </p>
          <p>
            Jordan form: <Table of={J.map((r) => r.map(signed))} />
          </p>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "20em" } as React.CSSProperties}>
          {of.map(({ value, ranks, sizes }) => (
            <p key={value}>
              For <i>λ</i> = {signed(value)} the ranks of the powers of <i>A</i> − <i>λ</i> are {ranks.join(", ")}. {sizes.length > 1 ? `So there are ${sizes.length} blocks, of the sizes ${sizes.join(" and ").replace("1 and 1 and 1", "1, 1 and 1")}.` : `So there is one block, of size ${sizes[0]}.`}
            </p>
          ))}
          <p className="big">{count === 3 ? "A basis of eigenvectors." : `${count === 1 ? "One block" : "Two blocks"}.`}</p>
          <p>
            {of.length === 3
              ? "With three different numbers on the diagonal the other entries do not matter at all."
              : count === 3
                ? "All blocks have size one. Which entry can you change so that this is lost?"
                : "Which entries can you change without changing the form, and which make it jump?"}
          </p>
        </div>
      </div>
    </>
  );
}
