import type { ReactNode } from "react";

const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹";

/** The reading font has the raised digits 1, 2 and 3 but no others. This sets the others as <sup>. */
export const raised = (text: string): ReactNode[] => text.split(/([⁰⁴-⁹]+)/).map((t, i) => (i % 2 ? <sup key={i} style={{ fontSize: "0.62em", lineHeight: 0, verticalAlign: "0.5em" }}>{[...t].map((d) => UP.indexOf(d)).join("")}</sup> : t));
