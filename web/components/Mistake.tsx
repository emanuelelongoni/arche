"use client";

import Link from "next/link";
import { usePathname } from "next/navigation";
import { useEffect, useMemo, useRef, useState } from "react";
import type { MistakeView } from "../lib/mistakes";
import { keep, drilled, type Result } from "../lib/study/drilled";
import { inTurn, leadOf, pageOf } from "../lib/study/signs";
import { Drill } from "./Drill";

/**
 * After a wrong answer that fits a mistake which comes back: its name, a question about just that, and if this goes wrong
 * too, the way to the reading where the idea behind it is built up. `from` is the drill in which it was made.
 */
export function Mistake({ id, from }: { id: string; from: string }) {
  const [m, set] = useState<MistakeView | null>(null);
  const [turn, go] = useState(-1);
  const [result, setResult] = useState<Result | null>(null);
  const here = usePathname();
  const box = useRef<HTMLDivElement>(null);
  useEffect(() => {
    let gone = false;
    // Without it the explanation stands alone, as it does for other mistakes.
    fetch(`/mistake/${id}`)
      .then((r) => (r.ok ? (r.json() as Promise<MistakeView>) : null))
      .then((x) => !gone && set(x), () => {});
    return () => void (gone = true);
  }, [id]);
  // In one order from the beginning: an answer given here must not change it.
  const ask = useMemo(() => m && inTurn(m.ask, from, new Set(drilled().log.map((l) => l.drill))), [m, from]);
  if (!m || !ask) return null;
  const drill = ask[turn];
  const next = () => {
    setResult(null);
    go(turn + 1);
    requestAnimationFrame(() => box.current?.focus({ preventScroll: true }));
  };
  const lead = leadOf(m.earlier, pageOf(from));
  const more = turn + 1 < ask.length;
  return (
    <div className="mistake">
      <p>
        Your answer fits a wrong rule: <em dangerouslySetInnerHTML={{ __html: m.says }} />
      </p>
      {!drill && more && (
        <p className="drill__acts">
          <button type="button" className="btn" onClick={next}>
            Ask me about just that
          </button>
        </p>
      )}
      {drill && (
        <div ref={box} tabIndex={-1} aria-label="A question about just that" role="group">
          <Drill
            key={drill.id}
            drill={drill}
            alone
            onDone={(r, given) => {
              setResult(r);
              const elsewhere = pageOf(drill.id) !== pageOf(from);
              keep((k) => k.log.push({ drill: drill.id, result: r, given, at: Date.now(), ...(elsewhere && { by: "next" as const }) }));
            }}
          />
        </div>
      )}
      {result === "right" && <p>This time you did not use that rule.</p>}
      {(result ? result !== "right" : !ask.length) && (
        <p>
          {here === lead.href ? (
            "The idea behind it is built up on this page. "
          ) : (
            <>
              The idea behind it is built up in{" "}
              <Link href={lead.href}>
                <span dangerouslySetInnerHTML={{ __html: lead.title }} />
              </Link>{" "}
            </>
          )}
          {more && (
            <button type="button" className="drill__link" onClick={next}>
              Another question about it
            </button>
          )}
        </p>
      )}
    </div>
  );
}
