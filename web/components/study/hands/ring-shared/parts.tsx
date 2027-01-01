"use client";

import { Children, Fragment, cloneElement, isValidElement, type CSSProperties, type ComponentProps, type ReactNode } from "react";
import { Choose as Plain } from "../kit";
import "./parts.css";

export type Shade = "yes" | "warm" | "off" | undefined;

/** The same words with every exponent, such as ⁴ or ⁻¹, set as a raised number: the reading font has only ¹, ² and ³. Drawings stay as they are. */
export function rich(node: ReactNode): ReactNode {
  if (typeof node === "string") return node.split(/([⁻⁰¹²³⁴-⁹]+)/).map((s, i) => (i % 2 ? <sup key={i} className="up">{[...s].map((c) => (c === "⁻" ? "−" : "⁰¹²³⁴⁵⁶⁷⁸⁹".indexOf(c))).join("")}</sup> : s));
  if (Array.isArray(node)) return Children.toArray(node).map((x, i) => (typeof x === "string" ? <Fragment key={`text ${i}`}>{rich(x)}</Fragment> : rich(x)));
  if (!isValidElement<{ children?: ReactNode }>(node) || node.type === "svg" || (typeof node.type !== "string" && node.type !== Fragment)) return node;
  const { children } = node.props;
  return children === undefined ? node : cloneElement(node, undefined, rich(children));
}
export const Up = ({ children }: { children: ReactNode }) => <>{rich(children)}</>;
export const Choose = ({ names, ...rest }: ComponentProps<typeof Plain>) => <Plain names={names.map(rich)} {...rest} />;

/** A row of numbers. With `on` each can be touched. `shade` says how one is marked, `at` which one is chosen. */
export function Chips<T>({ of, label, shade, at, on, say, before }: { of: T[]; label: string; shade?: (x: T, i: number) => Shade; at?: number; on?: (x: T, i: number) => void; say?: (x: T) => ReactNode; before?: ReactNode }) {
  return (
    <div className={before === undefined ? "chips" : "chips chips--row"} role="group" aria-label={label}>
      {before !== undefined && <small>{before}</small>}
      {of.map((x, i) => {
        const said = say ? rich(say(x)) : String(x);
        return on ? (
          <button key={i} type="button" data-on={shade?.(x, i)} aria-pressed={i === at} onClick={() => on(x, i)}>
            {said}
          </button>
        ) : (
          <span key={i} data-on={shade?.(x, i)}>
            {said}
          </span>
        );
      })}
    </div>
  );
}

/** A matrix, by its rows. */
export const Mat = ({ rows, label }: { rows: ReactNode[][]; label?: string }) => (
  <span className="ringmat" role={label && "img"} aria-label={label} style={{ "--n": rows[0].length } as CSSProperties}>
    {rows.flat().map((x, i) => (
      <span key={i}>{x}</span>
    ))}
  </span>
);

/** The words beside a tool. They keep their height while they change. */
export const Say = ({ high, children }: { high: string; children: ReactNode }) => (
  <div className="duo__say" aria-live="polite" style={{ "--say": high } as CSSProperties}>
    {rich(children)}
  </div>
);

/** x, y and z */
export const and = (all: (string | number)[]) => (all.length < 2 ? String(all[0] ?? "") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
/** Exponents, as small raised numbers in plain text. */
export const raised = (n: number) => [...String(n)].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[Number(c)] ?? "⁻").join("");
