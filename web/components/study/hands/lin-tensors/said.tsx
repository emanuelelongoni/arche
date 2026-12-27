import { Fragment } from "react";
import { say as plain } from "../lin-det/parts";
import "./said.css";

/** The sign of the tensor product, in the letters of the formulas. */
export const Tensor = () => <span className="tensor-sign">⊗</span>;
/** A sentence in which *v* stands for a letter in italics, and ⊗ for the sign. */
export const say = (text: string) =>
  text.split("⊗").map((t, i) => (
    <Fragment key={i}>
      {i > 0 && <Tensor />}
      {plain(t)}
    </Fragment>
  ));
