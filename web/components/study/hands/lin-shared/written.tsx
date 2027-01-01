import { Combination, Ratio, Table } from "./parts";
import type { Q } from "./exact";

/** A polynomial, the highest power first. The letter can be the name of an operator. */
export const Polynomial = ({ of, t = "t" }: { of: Q[]; t?: string }) => (
  <Combination
    of={of
      .map((c, k) => ({
        c,
        v: k ? (
          <>
            <i>{t}</i>
            {k > 1 && <sup>{k}</sup>}
          </>
        ) : undefined,
      }))
      .reverse()}
  />
);
/** A matrix of rational numbers. */
export const Exact = ({ of }: { of: Q[][] }) => <Table of={of.map((r) => r.map((v, j) => <Ratio key={j} v={v} />))} />;
