"use client";

import Link from "next/link";
import type { Belief } from "../../lib/study/known";
import type { NextData } from "../../lib/study/next";

const LEAF = "M0 0C9 -6 11 -17 0 -30C-11 -17 -9 -6 0 0Z";

/**
 * The readings as leaves of one plant: what is lower is needed by what is higher. A full leaf is one the reader
 * seems to have, a bud what is proposed, an outline what comes later. It shows how things hang together and is no
 * measure: there is no number on it.
 */
export function Grown({ data: d, belief: b, chosen, tree }: { data: NextData; belief: Belief; chosen: number[]; tree: number }) {
  const height = 720;
  const mine = (i: number) => d.readings[i].tree === tree;
  const kind = (i: number) => (chosen.includes(i) ? "next" : b.held[i] >= 0.75 ? "have" : b.held[i] >= 0.4 ? "perhaps" : "later");
  return (
    <figure className="grown">
      <svg viewBox={`0 -20 1000 ${height}`} role="group" aria-label={`${d.subjects[tree].title}: the readings, from the first at the bottom to the last at the top`}>
        <g aria-hidden="true">
          {d.readings.flatMap((r, i) =>
            (mine(i) ? r.needs.filter(mine) : []).map((j) => {
              const [x, y] = r.at;
              const [u, v] = d.readings[j].at;
              const mid = (v + y) / 2;
              const lit = b.held[j] >= 0.75 && (b.held[i] >= 0.75 || chosen.includes(i));
              return <path key={`${i}-${j}`} className="grown__stem" data-lit={lit || undefined} d={`M${u} ${v}C${u} ${mid} ${x} ${mid} ${x} ${y}`} />;
            }),
          )}
        </g>
        {d.readings.map((r, i) => {
          if (!mine(i)) return null;
          const [x, y] = r.at;
          // No two leaves lean alike; the lean says nothing.
          const lean = (((i * 7919) % 61) - 30) * 0.9;
          const n = chosen.indexOf(i);
          return (
            <Link key={r.id} href={r.href} prefetch={false} aria-label={r.plain} className="grown__leaf" data-kind={kind(i)}>
              <title>{r.plain}</title>
              <circle cx={x} cy={y - 14} r="24" fill="transparent" />
              <g transform={`translate(${x} ${y}) rotate(${lean})`}>
                <path d={LEAF} transform={`scale(${n === 0 ? 1.45 : 1.1})`} />
              </g>
            </Link>
          );
        })}
      </svg>
      <figcaption>
        <span>
          <Key kind="have" /> you seem to have it
        </span>
        <span>
          <Key kind="perhaps" /> not certain
        </span>
        <span>
          <Key kind="next" /> proposed now
        </span>
        <span>
          <Key kind="later" /> later
        </span>
      </figcaption>
    </figure>
  );
}

const Key = ({ kind }: { kind: string }) => (
  <svg viewBox="-12 -32 24 34" width="13" height="19" aria-hidden="true" className="grown__leaf" data-kind={kind}>
    <path d={LEAF} />
  </svg>
);
