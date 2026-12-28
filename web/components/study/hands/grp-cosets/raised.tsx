"use client";

import { Fragment, cloneElement, createElement, isValidElement, type ReactElement, type ReactNode } from "react";

const HIGH = "⁰¹²³⁴⁵⁶⁷⁸⁹⁻";
const LOW = "0123456789−";
const RUN = /([⁰¹²³⁴-⁹⁻]+)/;

/** Text in which powers are written as small raised letters. The reading font has only ¹, ² and ³ of these, so the others become a <sup>. */
export function raise(node: ReactNode): ReactNode {
  if (typeof node === "string") {
    if (!/[⁰⁴-⁹⁻]/.test(node)) return node;
    const parts = node.split(RUN).map((p, i) => (i % 2 && /[⁰⁴-⁹⁻]/.test(p) ? createElement("sup", { key: i, className: "csup" }, [...p].map((c) => LOW[HIGH.indexOf(c)]).join("")) : p));
    return createElement("span", null, ...parts);
  }
  if (Array.isArray(node)) return node.map(raise);
  if (!isValidElement(node) || node.type === "svg") return node;
  const { children } = (node as ReactElement<{ children?: ReactNode }>).props;
  if (children === undefined || typeof children === "function") return node;
  return cloneElement(node, undefined, ...(Array.isArray(children) ? children : [children]).map(raise));
}

/** A plate whose words may hold powers. Only what stands in the plate itself is changed, not what its components draw. */
export const Raised = ({ children }: { children: ReactNode }) => <>{(Array.isArray(children) ? children : [children]).map((c, i) => <Fragment key={i}>{raise(c)}</Fragment>)}</>;
