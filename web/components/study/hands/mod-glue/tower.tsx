"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { tower } from "./glue";
import "./glue.css";

const NAMES = [["0", "1", "2", "3"], ["(0, 0)", "(1, 0)", "(0, 1)", "(1, 1)"]];

/** Three layers of two elements. The reader builds the lower two and says what the double of an element over the top is. */
export default function Tower() {
  const [kind, setKind] = useState(0);
  const [v, setV] = useState(0);
  const t = tower(kind === 0, v);
  return (
    <>
      <p>The lower two layers:</p>
      <Choose names={["a clock with four hours", "pairs, side by side"]} at={kind} on={(i) => (setKind(i), setV(0))} label="The lower two layers" />
      <p>Let <i>e</i> lie over the top. Its double 2<i>e</i> lies in the lower two layers. Choose it.{kind === 1 && " The first entry belongs to the lowest layer."}</p>
      <p className="mg-eq">2<i>e</i> =</p>
      <Choose names={NAMES[kind]} at={v} on={setV} label="The double of e" />
      <div className="mg-layers" aria-hidden="true">
        <span>top layer: <i>e</i></span>
        <i data-loose={!t.upper || undefined} />
        <span>middle layer</span>
        <i data-loose={kind === 1 || undefined} />
        <span>lowest layer</span>
      </div>
      <div aria-live="polite">
        <p>The lower two layers {kind ? "do not stick" : "stick"}. The upper two {t.upper ? "stick" : "do not stick"}.</p>
        <p className="big">4<i>e</i> = {kind ? "(0, 0)" : t.four}</p>
        <p>{t.four ? "The rule “four times anything is 0” is broken." : "The rule “four times anything is 0” holds."} You have built {t.name}.</p>
      </div>
      <p>Is there a choice for which both joints stick and the rule holds?</p>
    </>
  );
}
