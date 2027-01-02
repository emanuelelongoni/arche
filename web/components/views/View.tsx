"use client";

import Link from "next/link";
import { useEffect, useLayoutEffect, useMemo, useRef, useState } from "react";
import { orderOf, reach, wayTo, type Order } from "../../lib/views/order";
import { sceneOf, type SceneName } from "../../lib/views/scenes";
import { Space } from "../../lib/views/space";
import { FLOOR, FLOORS, VIEWS, type OrderIn } from "../../lib/views/types";
import { Close, Finder, Head, Rows, useData, Waiting } from "./parts";
import { viewTop } from "./ViewBar";

/** Goals to begin with. */
const GOALS: [name: string, readings: string[]][] = [
  ["Sylow’s theorems", ["dev.grp.sylow.conjugacy.conjugate-and-counted"]],
  ["Groups of small order", ["dev.grp.sylow.order-pq.how-many-groups", "dev.grp.sylow.order-sixty.only-one-simple-group"]],
  ["Can a Fourier series fail?", ["dev.ana.fourier.divergence.half-of-a-small-sum"]],
];
const RELATED = {
  "throws-light-on": { below: "Throws light on", above: "Seen in the light of", first: "The brightest lamps", count: (n: number) => `Helps to see ${n} others` },
  "is-a-case-of": { below: "Its cases", above: "It is a case of", first: "The widest", count: (n: number) => `${n} cases` },
};
const readings = (n: number) => (n === 1 ? "one reading" : `${n} readings`);
/** A set with one thing put in, or taken out if it was there. */
const turned = (set: number[], i: number) => (set.includes(i) ? set.filter((x) => x !== i) : [...set, i]);

/** One order of the catalogue: a picture that can be turned, and beside it the same in words. */
export function View({ view }: { view: SceneName }) {
  const data = useData<OrderIn>(view);
  if (!data || data === "lost")
    return (
      <aside className="view__side">
        <Head view={view} />
        <Waiting lost={data === "lost"} />
      </aside>
    );
  return <Shown view={view} data={data} />;
}

function Shown({ view, data }: { view: SceneName; data: OrderIn }) {
  const { items, subjects } = data;
  const order = useMemo(() => orderOf(items.length, data.ties), [data, items]);
  // The address keeps what is chosen, so that the way back leads here and a view can be sent to somebody.
  const [asked] = useState((): { at: number | null; goals: number[]; known: number[]; subject: number | null } => {
    const q = new URLSearchParams(window.location.search);
    const at = new Map(items.map((x, i) => [x.id, i]));
    const of = (name: string) => (q.get(name) ?? "").split(",").flatMap((id) => at.get(id) ?? []);
    const s = subjects.findIndex((x) => x.id === q.get("in"));
    return { at: of("at")[0] ?? null, goals: of("to"), known: of("know"), subject: s < 0 ? null : s };
  });
  const [at, setAt] = useState(asked.at);
  const [goals, setGoals] = useState(asked.goals);
  const [known, setKnown] = useState(asked.known);
  const [subject, setSubject] = useState(asked.subject);
  const [typed, setTyped] = useState("");
  /** Which mobile was asked for from the panel. It hangs in the hall until another is asked for that does not. */
  const [wanted, setWanted] = useState(asked.at);

  const canvas = useRef<HTMLCanvasElement>(null);
  const side = useRef<HTMLElement>(null);
  const space = useRef<Space | null>(null);
  /** Whether the next choice should turn the picture: not when it was made in the picture. */
  const move = useRef(true);
  const way = useMemo(() => wayTo(order, goals, known), [order, goals, known]);
  const scene = useMemo(() => sceneOf(view, data, order, subject, wanted), [view, data, order, subject, wanted]);

  // A layout effect, since only its clean-up comes before the canvas and the panel leave the page: the picture hears of that as a new size, and would ask the panel where it is.
  useLayoutEffect(() => {
    const s = new Space(
      canvas.current!,
      {
        title: (i) => items[i].title,
        onPick: (i) => {
          move.current = false;
          setAt(i);
          setTyped("");
        },
        covered: () => {
          const box = side.current!.getBoundingClientRect();
          const top = viewTop();
          return window.innerWidth > 760 ? { left: box.right + 8, top, bottom: 0 } : { left: 0, top, bottom: window.innerHeight - box.top };
        },
      },
      window.matchMedia("(prefers-reduced-motion: reduce)").matches,
    );
    space.current = s;
    let here = true;
    void document.fonts.ready.then(() => here && s.stir());
    // For the tests.
    (window as unknown as { space?: Space }).space = s;
    // On a phone the panel grows and shrinks, and the picture has what is left.
    const grown = new ResizeObserver(() => s.stir());
    grown.observe(side.current!);
    return () => {
      here = false;
      grown.disconnect();
      s.destroy();
    };
  }, [items]);

  useEffect(() => space.current!.show(scene), [scene]);
  useEffect(() => {
    const own = at === null ? [] : [at, ...reach(order.down, at)];
    const lit = view === "rests-on" ? (goals.length || at !== null ? [...way, ...goals, ...own] : null) : at === null ? null : [...own, ...reach(order.up, at)];
    space.current!.choose(at, lit, goals, move.current);
    if (at === null && move.current && goals.length) space.current!.face(goals[goals.length - 1]);
    move.current = true;
  }, [scene, view, order, at, goals, way]);
  // In newer browsers scrollTo gives a promise back, which an effect must not.
  useEffect(() => void side.current!.scrollTo(0, 0), [at]);

  useEffect(() => {
    const q = new URLSearchParams();
    const put = (name: string, of: number[]) => of.length && q.set(name, of.map((i) => items[i].id).join(","));
    put("at", at === null ? [] : [at]);
    put("to", goals);
    put("know", known);
    if (subject !== null) q.set("in", subjects[subject].id);
    // Ids and commas may stand in an address as they are.
    const say = q.toString().replaceAll("%2C", ",").replaceAll("%2F", "/");
    window.history.replaceState(window.history.state, "", window.location.pathname + (say && `?${say}`));
  }, [items, subjects, at, goals, known, subject]);

  // Before the page is painted, so that Escape works from the first moment that there is something to let go of.
  useLayoutEffect(() => {
    const key = (e: KeyboardEvent) => {
      if (e.key !== "Escape" || document.querySelector("dialog[open], .going-veil, .sheet-veil")) return;
      if (typed) setTyped("");
      else setAt(null);
    };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  }, [typed]);

  const pick = (i: number | null) => {
    if (i !== null && !space.current!.has(i)) setWanted(i);
    setAt(i);
    setTyped("");
  };
  const title = (i: number) => items[i].title;
  const goal = (i: number) => {
    setGoals(turned(goals, i));
    setKnown(known.filter((x) => x !== i));
    if (!goals.includes(i)) setAt(null);
  };
  const know = (i: number) => {
    setKnown(turned(known, i));
    setGoals(goals.filter((x) => x !== i));
    if (goals.some((x) => x !== i)) setAt(null);
  };

  return (
    <>
      <canvas ref={canvas} tabIndex={0} role="application" aria-label={`${VIEWS[view].title}, as a picture that can be turned. Arrow keys turn it, plus and minus zoom, Escape lets go of what is chosen. The panel says the same in words.`} />
      <aside ref={side} className="view__side" aria-label="What is chosen">
        <Head view={view} />
        <Finder label={VIEWS[view].find} titles={items.map((x) => x.title)} typed={typed} setTyped={setTyped} onPick={pick}>
          {at !== null ? (
            <Said key={at} view={view} data={data} order={order} at={at} pick={pick} goal={goals.includes(at)} known={known.includes(at)} onGoal={() => goal(at)} onKnow={() => know(at)} />
          ) : view === "rests-on" ? (
            <>
              <h3>For example</h3>
              <p className="view__row">
                {GOALS.map(([name, ids]) => {
                  const of = ids.map((id) => items.findIndex((x) => x.id === id)).filter((i) => i >= 0);
                  const on = of.every((i) => goals.includes(i));
                  return (
                    of.length > 0 && (
                      <button key={name} type="button" aria-pressed={on} onClick={() => setGoals([...goals.filter((i) => !of.includes(i)), ...(on ? [] : of)])}>
                        {name}
                      </button>
                    )
                  );
                })}
              </p>
              {goals.length > 0 && (
                <>
                  <h3>{way.length ? `On the way, from the bottom up: ${readings(way.length)}` : "You know all of it"}</h3>
                  <Rows of={way} title={title} note={(i) => (goals.includes(i) ? "Where you want to get" : undefined)} onPick={pick} most={200} />
                </>
              )}
              {known.length > 0 && (
                <>
                  <h3>What you know, with all beneath it</h3>
                  <Rows of={known} title={title} onPick={pick} />
                </>
              )}
            </>
          ) : view === "is-made-of" ? (
            FLOORS.slice(0, 5).map((name, floor) => (
              <div key={name}>
                <h3>{name}</h3>
                <Rows of={items.flatMap((x, i) => (x.floor === floor ? [i] : []))} title={title} onPick={pick} most={floor === 4 ? 0 : 40} />
              </div>
            ))
          ) : (
            <Widest view={view} data={data} order={order} subject={subject} pick={pick} onSubject={(s) => (setSubject(s), setWanted(null))} />
          )}
        </Finder>
      </aside>
    </>
  );
}

/** The general statements with the most below them, and for the mobiles the way to those of one subject. */
function Widest({ view, data, order, subject, pick, onSubject }: { view: keyof typeof RELATED; data: OrderIn; order: Order; subject: number | null; pick(i: number): void; onSubject(s: number | null): void }) {
  const { items, subjects } = data;
  const all = items.flatMap((x, i) => (order.down[i].length && (subject === null || x.subject === subject) ? [i] : []));
  all.sort((a, b) => order.down[b].length - order.down[a].length || a - b);
  const heads = new Set(items.flatMap((x, i) => (order.up[i].length ? [] : [x.subject])));
  return (
    <>
      {view === "is-a-case-of" && (
        <>
          <h3>One subject</h3>
          <p className="view__row view__row--small">
            {subjects.map((s, i) => heads.has(i) && { s, i }).filter((x) => !!x).sort((a, b) => a.s.title.localeCompare(b.s.title)).map(({ s, i }) => (
              <button key={s.id} type="button" aria-pressed={i === subject} onClick={() => onSubject(i === subject ? null : i)}>
                {s.title}
              </button>
            ))}
          </p>
        </>
      )}
      <h3>{RELATED[view].first}</h3>
      <Rows of={all.slice(0, 60)} title={(i) => items[i].title} note={(i) => (order.down[i].length > 1 ? RELATED[view].count(order.down[i].length) : undefined)} onPick={pick} most={12} />
    </>
  );
}

interface SaidProps {
  view: SceneName;
  data: OrderIn;
  order: Order;
  at: number;
  goal: boolean;
  known: boolean;
  pick(i: number | null): void;
  onGoal(): void;
  onKnow(): void;
}
/** What is chosen, and what is directly below and above it. */
function Said({ view, data, order, at, goal, known, pick, onGoal, onKnow }: SaidProps) {
  const { items, subjects, ties } = data;
  const x = items[at];
  const rows = (name: string, of: Order["down"][number], most = 40) =>
    of.length > 0 && (
      <>
        <h3>{name}</h3>
        <Rows of={of.map(([i]) => i)} title={(i) => items[i].title} note={(_, k) => ties[of[k][1]][2]} onPick={pick} most={most} />
      </>
    );
  const down = order.down[at];
  const up = order.up[at];
  const where = [x.floor !== undefined && FLOOR[x.floor], x.subject >= 0 && subjects[x.subject].title, x.floor === undefined && x.note].filter(Boolean).join(", ");
  const beneath = view === "rests-on" ? reach(order.down, at).size : 0;
  const above = view === "rests-on" ? reach(order.up, at).size : 0;
  return (
    <div className="view__said">
      <Close onClick={() => pick(null)} />
      <p className="quiet">{where}</p>
      <h2>{x.title}</h2>
      {x.floor !== undefined && x.note && <p>{x.note}</p>}
      {view === "rests-on" && (
        <p className="quiet">
          {beneath ? `Rests on ${readings(beneath)}.` : "Rests on no other reading."} {above > 0 && (above === 1 ? "One rests on it." : `${above} rest on it.`)}
        </p>
      )}
      <p className="view__row">
        <Link href={x.href} prefetch={false}>
          Read it
        </Link>
        {view === "rests-on" && (
          <>
            <button type="button" aria-pressed={goal} onClick={onGoal}>
              I want to get here
            </button>
            <button type="button" aria-pressed={known} onClick={onKnow}>
              I know this
            </button>
          </>
        )}
      </p>
      {view === "rests-on" ? (
        <>
          {rows("Directly beneath", down)}
          {rows("Directly above", up, 8)}
        </>
      ) : view === "is-made-of" ? (
        FLOORS.map((name, f) => {
          const near = [...up, ...down].filter(([i]) => items[i].floor === f);
          return <div key={name}>{rows(f < x.floor! ? `Part of: ${name}` : name, near)}</div>;
        })
      ) : (
        <>
          {rows(RELATED[view].below, down)}
          {rows(RELATED[view].above, up)}
        </>
      )}
    </div>
  );
}
