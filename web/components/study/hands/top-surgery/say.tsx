import { Fragment } from "react";

/** A sentence with letters between underscores and exponents in ^{ }. */
export function Say({ of }: { of: string }) {
  return of.replaceAll(" = ", "\u00a0=\u00a0").split(/(_[a-z]+_|\^\{[^}]+\})/).map((t, i) => (
    <Fragment key={i}>{i % 2 === 0 ? t : t[0] === "_" ? <i>{t.slice(1, -1)}</i> : <sup>{t.slice(2, -1)}</sup>}</Fragment>
  ));
}
