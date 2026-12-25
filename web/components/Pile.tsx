"use client";

import { useEffect, useRef, useState } from "react";
import { caseOf, draw, type DrillView, type FamilyView, type PileView } from "../lib/drill";
import { drilled, keep, onDone as onArrival, type Result } from "../lib/study/drilled";
import { Check } from "./Check";
import { Drill } from "./Drill";

const asked = new Map<string, Promise<FamilyView>>();
/** The words and cases of a family, fetched once. A failure is forgotten, so that one may try again. */
const family = (name: string) => {
  const f =
    asked.get(name) ??
    fetch(`/drill/${name}`).then((r) => {
      if (!r.ok) throw new Error(`${r.status}`);
      return r.json() as Promise<FamilyView>;
    });
  asked.set(name, f);
  f.catch(() => asked.delete(name));
  return f;
};

/** A drill whose numbers change, drawn when it is reached. */
function Drawn({ name, onDone }: { name: string; onDone: (r: Result, given: unknown, d: DrillView) => void }) {
  const [drill, set] = useState<DrillView | null>(null);
  const [failed, fail] = useState(0);
  const [again, retry] = useState(0);
  useEffect(() => {
    let gone = false;
    void Promise.all([family(name), import("../lib/say")]).then(
      ([f, { say, line }]) => {
        if (gone) return;
        const c = draw(f, drilled().met[name] ?? []);
        keep((k) => {
          const met = k.met[name] ?? [];
          k.met[name] = met.length >= f.cases.length ? [c.case] : [...new Set([...met, c.case])];
        });
        set(caseOf(f, c, say, line));
      },
      () => !gone && fail((n) => n + 1),
    );
    return () => void (gone = true);
  }, [name, again]);
  if (drill) return <Drill drill={drill} onDone={(r, given) => onDone(r, given, drill)} />;
  if (failed > again)
    return (
      <p className="drill__tip">
        This one could not be fetched.{" "}
        <button type="button" className="drill__link" onClick={() => retry(failed)}>
          Try again
        </button>
      </p>
    );
  return <div className="drill drill--wait" aria-busy="true" />;
}

/**
 * One drill at a time, the next one behind it. A circle is full when a drill was right without help,
 * and half full when it was not. A finished pile closes to a line; it gives more of a kind whose numbers change.
 */
export function Pile({ pile: p }: { pile: PileView }) {
  const fixed = p.items.filter((i) => i.type !== "family");
  const more = p.items.filter((i) => i.type === "family");
  // What this browser remembers is known only after the page has come alive.
  const [results, setResults] = useState<Result[]>([]);
  const [at, go] = useState<{ n: number; again: boolean } | null>({ n: 0, again: false });
  const [done, setDone] = useState(false);
  const box = useRef<HTMLElement>(null);
  // Until something is answered here, it also follows what comes from another device.
  const touched = useRef(false);
  useEffect(() => {
    const look = () => {
      const r = drilled().piles[p.id] ?? [];
      if (touched.current || !r.length) return;
      setResults(r);
      go(r.length >= p.show ? null : { n: r.length, again: false });
    };
    look();
    return onArrival(look);
  }, [p.id, p.show]);

  const item = at && (at.n < fixed.length ? fixed[at.n] : more.length ? more[(at.n - fixed.length) % more.length] : fixed[at.n % fixed.length]);
  const finished = at?.again ? at.n + 1 >= fixed.length : results.length >= p.show;
  const answered = (id: string, r: Result, given: unknown, which?: string) => {
    if (done) return;
    touched.current = true;
    setDone(true);
    const next = at!.again ? results : [...results, r];
    setResults(next);
    keep((k) => {
      k.piles[p.id] = next;
      k.log.push({ drill: id, ...(which ? { case: which } : {}), result: r, given, at: Date.now() });
    });
  };
  const turn = (to: typeof at) => {
    setDone(false);
    go(to);
    requestAnimationFrame(() => {
      box.current?.scrollIntoView({ block: "nearest" });
      box.current?.focus({ preventScroll: true });
    });
  };
  const circles = Math.min(12, Math.max(p.show, results.length));
  const last = !more.length && results.length >= p.show - (done ? 0 : 1);
  return (
    <section className="pile" ref={box} tabIndex={-1} data-study="" data-shut={!at || undefined} data-last={last || undefined} aria-label="Exercises">
      <header>
        <span dangerouslySetInnerHTML={{ __html: p.title }} />
        <span className="pile__dots" role="img" aria-label={`${results.length} of ${p.show} done, ${results.filter((r) => r === "right").length} without help`}>
          {Array.from({ length: circles }, (_, i) => (
            <i key={i} data-done={results[i] && (results[i] === "right" ? "full" : "half")} />
          ))}
        </span>
      </header>
      {item && (
        <div key={`${at!.n}${at!.again}`}>
          {item.type === "drill" && <Drill drill={item.drill} onDone={(r, given) => answered(item.drill.id, r, given)} />}
          {item.type === "check" && <Check check={item.check} plain onDone={(r) => answered(item.check.id, r, null)} />}
          {item.type === "family" && <Drawn name={item.name} onDone={(r, given, d) => answered(d.id, r, given, d.case)} />}
        </div>
      )}
      {(done || !at) && (
        <p className="pile__next">
          {!at ? (
            <button type="button" className="drill__link" onClick={() => turn(more.length ? { n: Math.max(results.length, fixed.length), again: false } : { n: 0, again: true })}>
              {more.length ? "Another one" : "Look again"}
            </button>
          ) : (
            <>
              {(!finished || more.length > 0) && (
                <button type="button" className={finished ? "drill__link" : "btn btn--primary"} onClick={() => turn({ n: at.n + 1, again: at.again })}>
                  {finished ? "Another one" : "Next"}
                </button>
              )}
              {finished && (
                <button type="button" className="btn btn--primary" onClick={() => turn(null)}>
                  Close
                </button>
              )}
            </>
          )}
        </p>
      )}
    </section>
  );
}
