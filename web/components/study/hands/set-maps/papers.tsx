"use client";

import { Fragment, useState } from "react";
import { Scrub } from "../kit";
import { upTo } from "./maps";
import { count, listed } from "./words";
import "./papers.css";

const TOWNS = "abcdef";
const twice = (o: number[]) => o.find((v, i) => o.indexOf(v) < i);

/** Two pages of temperatures, with towns in common or without. Is there a list for all six towns, and only one? */
export default function Papers() {
  const [{ p, q, north, south }, set] = useState({ p: 4, q: 4, north: [14, 15, 17, 18, 19, 21], south: [14, 15, 17, 19, 21, 14] });
  const put = (change: object) => set({ p, q, north, south, ...change });
  const [inN, inS] = [(i: number) => i < p, (i: number) => i >= 6 - q];
  const towns = upTo(6);
  const clash = towns.filter((i) => inN(i) && inS(i) && north[i] !== south[i]);
  const gap = towns.filter((i) => !inN(i) && !inS(i));
  const shared = towns.filter((i) => inN(i) && inS(i));
  const whole = towns.map((i) => (inN(i) ? north[i] : south[i]));
  const name = (o: number[]) => listed(o.map((i) => TOWNS[i]));
  const again = !clash.length && !gap.length && twice(north.slice(0, p)) === undefined && twice(south.slice(6 - q)) === undefined ? twice(whole) : undefined;
  return (
    <>
      <p>
        The paper N prints the first <Scrub value={p} min={0} max={6} px={26} label="Towns in the paper N" on={(v) => put({ p: v })} /> of six towns, the paper S the last <Scrub value={q} min={0} max={6} px={26} label="Towns in the paper S" on={(v) => put({ q: v })} />. Pull the temperatures too.
      </p>
      <div className="duo">
        <div className="papers">
          <span className="head" />
          <span className="head">N</span>
          <span className="head">S</span>
          <span className="head">one list</span>
          {towns.map((i) => (
            <Fragment key={i}>
              <i>{TOWNS[i]}</i>
              {inN(i) ? <span className="page-n"><Scrub value={north[i]} min={0} max={30} label={`Town ${TOWNS[i]} in N`} on={(v) => put({ north: north.map((o, j) => (j === i ? v : o)) })} /></span> : <span />}
              {inS(i) ? <span className="page-s"><Scrub value={south[i]} min={0} max={30} label={`Town ${TOWNS[i]} in S`} on={(v) => put({ south: south.map((o, j) => (j === i ? v : o)) })} /></span> : <span />}
              <span className="whole" data-is={clash.includes(i) ? "clash" : gap.includes(i) ? "gap" : undefined}>
                {clash.includes(i) ? `${north[i]} or ${south[i]}` : gap.includes(i) ? "anything" : whole[i]}
              </span>
            </Fragment>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">{clash.length ? "No list agrees with both pages." : gap.length ? "There are many lists." : "There is exactly one list."}</p>
          {clash.length > 0 && (
            <p>
              {clash.length === 1 ? "Town" : "Towns"} {name(clash)}: the pages contradict each other. A town has one temperature.
            </p>
          )}
          {gap.length > 0 && (
            <p>
              Nobody prints {gap.length === 1 ? "town" : "towns"} {name(gap)}. {clash.length ? "That alone would leave a choice." : "Any temperature will do there, and each makes another list."}
            </p>
          )}
          {!clash.length && !gap.length && <p>{shared.length ? `The pages agree in the ${count(shared.length, "town")} that they share, and no town is left out.` : "No town stands in both, so there was nothing to compare. You may pull every number as you like."}</p>}
          {again !== undefined && <p>No page has the same temperature twice. But the whole list has {again} twice: neither page could see it.</p>}
        </div>
      </div>
    </>
  );
}
