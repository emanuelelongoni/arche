import { Fragment } from "react";
import { Up } from "../grp-permutations/draw";

/** A sentence in which ^4 or ^−1 stands for a raised number. The reading font has no raised digits from 4 on. */
export const Raised = ({ children }: { children: string }) => (
  <>
    {children.split(/\^([−\d]+)/).map((s, i) => (
      <Fragment key={i}>{i % 2 ? <Up>{s}</Up> : s}</Fragment>
    ))}
  </>
);
