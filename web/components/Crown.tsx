"use client";

import Link from "next/link";
import { useRouter } from "next/navigation";
import { useCallback, useEffect, useMemo, useRef, useState, type KeyboardEvent, type ReactNode } from "react";
import { moved } from "../data/garden.json";
import { CrownEngine } from "../lib/crown/engine";
import { LEVELS, nameOf, samePick, tiesOf, type CrownIn, type Level, type Pick } from "../lib/crown/types";
import { Header } from "./Mark";

const LEVEL_NAMES: Record<Level, string> = { questions: "Questions", ideas: "Ideas", subjects: "Subjects", treatises: "Treatises", inquiries: "Inquiries", readings: "Readings" };
const NARROW = "(max-width: 720px)";
/** The panel: something chosen, or the list of what goes through all subjects. */
type Panel = Pick | "questions" | "ideas" | null;

const old = (name: string) => (moved as Record<string, string>)[`/inquiry/${name}`]?.slice("/inquiry/".length) ?? name;

/** What the address asks for. `in`: a subject, treatise or inquiry. `at`: a reading. */
function asked(data: CrownIn, search: string): { panel: Panel; middle: number | null; at: string | null } {
  const q = new URLSearchParams(search);
  const find = (type: Pick["type"], list: { id: string }[], id: string | null): Pick | null => {
    const index = id ? list.findIndex((x) => x.id === id) : -1;
    return index < 0 ? null : { type, index };
  };
  const name = q.get("in") && old(q.get("in")!);
  const reading = q.get("at");
  const home = reading ? data.inquiries.findIndex((i) => i.readings.some((r) => r.href === `/read/${reading}`)) : -1;
  const panel =
    find("question", data.questions, q.get("ask")) ??
    find("idea", data.ideas, q.get("idea")) ??
    (home >= 0 ? ({ type: "inquiry", index: home } as const) : null) ??
    find("subject", data.subjects, name) ??
    find("inquiry", data.inquiries, name) ??
    find("treatise", data.treatises, name);
  const middle = panel?.type === "question" ? data.questions[panel.index].steps[0].at : (find("inquiry", data.inquiries, q.get("middle"))?.index ?? null);
  return { panel, middle, at: q.get("view") };
}

function address(data: CrownIn, panel: Panel, middle: number | null, at: string | null): string {
  const q = new URLSearchParams();
  if (panel && typeof panel === "object") {
    const { type, index } = panel;
    const list = { subject: data.subjects, treatise: data.treatises, inquiry: data.inquiries, idea: data.ideas, question: data.questions }[type];
    q.set(type === "idea" ? "idea" : type === "question" ? "ask" : "in", list[index].id);
  }
  if (middle !== null && !(typeof panel === "object" && panel?.type === "question")) q.set("middle", data.inquiries[middle].id);
  if (at) q.set("view", at);
  return q.size ? `/map?${q}` : "/map";
}

export function Crown({ data, children }: { data: CrownIn; children: ReactNode }) {
  const canvas = useRef<HTMLCanvasElement>(null);
  const engine = useRef<CrownEngine | null>(null);
  const side = useRef<HTMLElement>(null);
  const router = useRouter();
  const [panel, setPanel] = useState<Panel>(null);
  const [level, setLevel] = useState<Level>("subjects");
  const [middle, setMiddle] = useState<number | null>(null);
  const [listed, setListed] = useState(false);
  const [ready, setReady] = useState(false);
  const [why, setWhy] = useState<Record<string, string>>({});
  const now = useRef<Panel>(null);

  const show = useCallback(
    (next: Panel, go = true) => {
      const e = engine.current;
      if (!e) return;
      const before = now.current;
      now.current = next;
      setPanel(next);
      const pick = next && typeof next === "object" ? next : null;
      e.inset = insets(!!next);
      // A question turns the crown; whatever is chosen after it finds the crown as it was.
      if (pick?.type === "question") e.around(data.questions[pick.index].steps[0].at);
      else if (before && typeof before === "object" && before.type === "question") e.around(null);
      if (!pick && next === null && before && go) {
        e.pick(null);
        return;
      }
      e.pick(pick, go);
      if (!pick && next && go) e.flyTo(e.home());
      side.current?.scrollTo(0, 0);
    },
    [data],
  );

  useEffect(() => {
    let stop = () => {};
    const still = window.matchMedia("(prefers-reduced-motion: reduce)");
    const upright = window.matchMedia("(max-aspect-ratio: 4/5)");
    const start = () => {
      const first = !engine.current;
      const search = first ? window.location.search : address(data, now.current, engine.current!.middle, engine.current!.where()).slice("/map".length);
      stop();
      const { panel: at, middle: root, at: view } = asked(data, search);
      const settle = () => window.history.replaceState(window.history.state, "", address(data, now.current, e.middle, e.where()));
      const e: CrownEngine = new CrownEngine(
        canvas.current!,
        data,
        still.matches,
        {
          onPick: (p) => show(p && samePick(p, e.picked) && p.type !== "inquiry" ? null : p),
          onLevel: setLevel,
          onSettle: settle,
          onMiddle: setMiddle,
          open: (href, newTab) => {
            if (newTab) window.open(href, "_blank", "noopener");
            else {
              settle();
              router.push(href);
            }
          },
        },
        upright.matches,
        first && !search,
      );
      engine.current = e;
      now.current = at;
      setPanel(at);
      e.inset = insets(!!at);
      e.around(root, true);
      e.pick(at && typeof at === "object" ? at : null, false);
      e.jump((view && e.viewAt(view)) || (e.picked ? e.viewOf(e.picked) : e.home()));
      setReady(true);
      void document.fonts.ready.then(() => engine.current === e && e.measure());
      // For what is written on the crown (lib/study/space.ts).
      (window as unknown as { crown?: CrownEngine }).crown = e;
      stop = () => e.destroy();
    };
    start();
    still.addEventListener("change", start);
    upright.addEventListener("change", start);
    return () => {
      still.removeEventListener("change", start);
      upright.removeEventListener("change", start);
      stop();
      engine.current = null;
    };
  }, [data, router, show]);

  // The reasons of the links are many words, and are fetched when the first inquiry is chosen.
  const wanted = typeof panel === "object" && panel?.type === "inquiry" && !Object.keys(why).length;
  useEffect(() => {
    if (!wanted) return;
    fetch("/crown/why")
      .then((r) => (r.ok ? r.json() : {}))
      .then(setWhy, () => {});
  }, [wanted]);

  const out = useCallback(() => {
    if (listed) setListed(false);
    else if (now.current) show(null);
    else if (engine.current?.middle !== null) engine.current?.around(null);
    else engine.current?.flyTo(engine.current.home());
  }, [listed, show]);

  useEffect(() => {
    const esc = (ev: globalThis.KeyboardEvent) => ev.key === "Escape" && !ev.defaultPrevented && out();
    window.addEventListener("keydown", esc);
    return () => window.removeEventListener("keydown", esc);
  }, [out]);

  const keys = (ev: KeyboardEvent) => {
    const e = engine.current;
    if (!e || ev.metaKey || ev.ctrlKey || ev.altKey) return;
    const arrow = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[ev.key];
    if (arrow) e.step(arrow[0], arrow[1]);
    else if (ev.key === "+" || ev.key === "=") e.zoom(1.35);
    else if (ev.key === "-") e.zoom(1 / 1.35);
    else if (ev.key === "Enter" && panel) side.current?.querySelector<HTMLElement>("a, button")?.focus();
    else return;
    ev.preventDefault();
  };

  const toLevel = (l: Level) => {
    if (l === "questions" || l === "ideas") show(panel === l ? null : l);
    else {
      if (l === "subjects" || panel === "questions" || panel === "ideas") show(null, false);
      engine.current?.toLevel(l);
    }
  };
  const chosen = panel && typeof panel === "object" ? panel : null;
  const through = panel === "questions" || chosen?.type === "question" ? "questions" : panel === "ideas" || chosen?.type === "idea" ? "ideas" : null;
  const turned = middle !== null && chosen?.type !== "question";

  return (
    <div className="crown">
      <Header>
        <div className="top__side">
          <Link className="btn btn--quiet top__all" href="/library" prefetch={false}>
            Everything by name
          </Link>
          <button type="button" className="btn btn--quiet" aria-expanded={listed} onClick={() => setListed(!listed)}>
            {listed ? "As a crown" : "As a list"}
          </button>
        </div>
      </Header>

      <div className="crown__stage" data-ready={ready}>
        <canvas ref={canvas} tabIndex={0} role="application" aria-label="Mathematics as one crown seen from above. What rests on least is in the middle. Arrow keys go from inquiry to inquiry, Enter goes to what is said about it, plus and minus zoom, Escape goes out. The same content follows as a list." onKeyDown={keys} />
      </div>

      {panel && (
        <aside ref={side} className="side" aria-label="What is chosen" hidden={listed}>
          <button type="button" className="side__close" onClick={() => show(null, false)} aria-label="Close">
            <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
              <path d="M6 6l12 12M18 6L6 18" />
            </svg>
          </button>
          <Said data={data} panel={panel} middle={middle} why={why} show={show} around={(i) => engine.current?.around(i)} home={() => engine.current?.flyTo(engine.current.home())} />
        </aside>
      )}

      <div className="crown__foot" hidden={listed}>
        {turned && (
          <p className="crown__middle">
            <span>In the middle: {nameOf(data.inquiries[middle])}</span>
            <button type="button" onClick={() => engine.current?.around(null)}>
              Turn it back
            </button>
          </p>
        )}
        <nav className="levels" aria-label="How near">
          {LEVELS.map((l) => (
            <button key={l} type="button" aria-pressed={through ? l === through : l === level} data-through={l === "questions" || l === "ideas" || undefined} onClick={() => toLevel(l)}>
              {LEVEL_NAMES[l]}
            </button>
          ))}
        </nav>
      </div>

      <section className="listing" data-on={listed} aria-label="The same as a list" onFocus={() => setListed(true)}>
        {children}
      </section>
    </div>
  );
}

/** What covers the crown at its edges. */
function insets(open: boolean) {
  if (window.matchMedia(NARROW).matches) return { left: 6, right: 6, top: 60, bottom: open ? Math.round(window.innerHeight * 0.46) : 70 };
  return { left: open ? 416 : 24, right: 24, top: 64, bottom: 68 };
}

interface SaidProps {
  data: CrownIn;
  panel: Exclude<Panel, null>;
  middle: number | null;
  why: Record<string, string>;
  show(p: Panel): void;
  around(i: number | null): void;
  home(): void;
}

function Said({ data, panel, middle, why, show, around, home }: SaidProps) {
  if (panel === "questions" || panel === "ideas") {
    const type = panel === "questions" ? "question" : "idea";
    return (
      <>
        <h2>{panel === "questions" ? "Seven questions to ask of everything" : "One idea through several subjects"}</h2>
        <p className="side__about">{panel === "questions" ? "Each one turns the crown: another inquiry comes to the middle, and everything else finds its place around it." : "Each one is a thread through the crown."}</p>
        <ul className="side__list">
          {data[panel].map((t, i) => (
            <li key={t.id}>
              <button type="button" onClick={() => show({ type, index: i })}>
                {type === "question" ? t.about : t.title}
              </button>
            </li>
          ))}
        </ul>
      </>
    );
  }
  const { type, index } = panel;
  const Inquiry = ({ i, says }: { i: number; says?: string }) => (
    <>
      <button type="button" onClick={() => show({ type: "inquiry", index: i })}>
        {nameOf(data.inquiries[i])}
      </button>
      {says && <p dangerouslySetInnerHTML={{ __html: says }} />}
    </>
  );

  if (type === "idea" || type === "question") {
    const t = type === "idea" ? data.ideas[index] : data.questions[index];
    const [root, ...rest] = t.steps;
    return (
      <>
        <p className="side__kind">
          <button type="button" onClick={() => show(type === "idea" ? "ideas" : "questions")}>
            {type === "idea" ? "All ideas" : "All questions"}
          </button>
        </p>
        <h2>{type === "idea" ? t.title : t.about}</h2>
        {type === "idea" ? (
          <>
            <p className="side__about">{t.about}</p>
            <ol className="side__steps">
              {t.steps.map((s) => (
                <li key={s.at}>
                  <button type="button" onClick={() => show({ type: "inquiry", index: s.at })}>
                    {nameOf(data.inquiries[s.at])}
                  </button>
                  <p>{s.says}</p>
                </li>
              ))}
            </ol>
          </>
        ) : (
          <>
            <h3>In the middle</h3>
            <ul className="side__list">
              <li>
                <Inquiry i={root.at} />
              </li>
            </ul>
            <h3>Where else to ask it</h3>
            <ul className="side__list">
              {rest.map((s) => (
                <li key={s.at}>
                  <Inquiry i={s.at} />
                </li>
              ))}
            </ul>
          </>
        )}
      </>
    );
  }

  if (type === "subject") {
    const s = data.subjects[index];
    const own = [...new Set(data.inquiries.filter((q) => q.subject === index).map((q) => q.treatise))];
    const share = (into: boolean) => {
      const count = new Map<number, number>();
      for (const t of tiesOf(data)) {
        if (!t.need) continue;
        const [a, b] = into ? [t.to, t.from] : [t.from, t.to];
        const other = data.inquiries[b].subject;
        if (data.inquiries[a].subject === index && other !== index) count.set(other, (count.get(other) ?? 0) + 1);
      }
      return [...count].sort((a, b) => b[1] - a[1]).slice(0, 5).map(([o]) => o);
    };
    return (
      <>
        <p className="side__kind">
          <button type="button" onClick={() => (show(null), home())}>
            All subjects
          </button>
        </p>
        <h2>{s.title}</h2>
        <p className="side__about">{s.about}</p>
        <h3>Its treatises</h3>
        <ul className="side__list">
          {own.map((t) => (
            <li key={t}>
              <button type="button" onClick={() => show({ type: "treatise", index: t })}>
                {data.treatises[t].title}
              </button>
              <p>{data.treatises[t].about}</p>
            </li>
          ))}
        </ul>
        {[true, false].map((into) => {
          const others = share(into);
          return (
            others.length > 0 && (
              <div key={String(into)}>
                <h3>{into ? "Takes most from" : "Gives most to"}</h3>
                <p className="side__row">
                  {others.map((o) => (
                    <button key={o} type="button" onClick={() => show({ type: "subject", index: o })}>
                      {data.subjects[o].title}
                    </button>
                  ))}
                </p>
              </div>
            )
          );
        })}
        <p className="side__go">
          <Link className="btn" href={s.href} prefetch={false}>
            The whole plan of {s.title.toLowerCase()}
          </Link>
        </p>
      </>
    );
  }

  if (type === "treatise") {
    const t = data.treatises[index];
    const own = data.inquiries.flatMap((q, i) => (q.treatise === index ? [i] : []));
    const subject = data.inquiries[own[0]]?.subject;
    return (
      <>
        {subject !== undefined && (
          <p className="side__kind">
            <button type="button" onClick={() => show({ type: "subject", index: subject })}>
              {data.subjects[subject].title}
            </button>
          </p>
        )}
        <h2>{t.title}</h2>
        <p className="side__about">{t.about}</p>
        <h3>Its inquiries</h3>
        <ul className="side__list">
          {own.map((i) => (
            <li key={i}>
              <Inquiry i={i} />
              {data.inquiries[i].title && <p>{data.inquiries[i].question}</p>}
            </li>
          ))}
        </ul>
      </>
    );
  }
  return <SaidOfInquiry {...{ data, index, middle, why, show, around, Inquiry }} />;
}

function SaidOfInquiry({ data, index, middle, why, show, around, Inquiry }: Chosen & { Inquiry(p: { i: number; says?: string }): ReactNode }) {
  const q = data.inquiries[index];
  const ideas = useMemo(() => data.ideas.flatMap((t, i) => (t.steps.some((s) => s.at === index) ? [i] : [])), [data, index]);
  const sorted = tiesOf(data).filter((t) => t.from === index || t.to === index).sort((a, b) => b.weight - a.weight);
  const ties: [string, { i: number; says?: string }[]][] = [
    ["Rests on", sorted.filter((t) => t.need && t.to === index).map((t) => ({ i: t.from, says: why[`${data.inquiries[t.from].id}>${q.id}`] }))],
    ["Goes on to", sorted.filter((t) => t.need && t.from === index).map((t) => ({ i: t.to, says: why[`${q.id}>${data.inquiries[t.to].id}`] }))],
    ["Compare", sorted.filter((t) => !t.need).map((t) => ({ i: t.from === index ? t.to : t.from, says: why[`${data.inquiries[t.from].id}>${data.inquiries[t.to].id}`] }))],
  ];
  return (
    <>
      <p className="side__kind">
        <button type="button" onClick={() => show({ type: "subject", index: q.subject })}>
          {data.subjects[q.subject].title}
        </button>
        <i aria-hidden="true" />
        <button type="button" onClick={() => show({ type: "treatise", index: q.treatise })}>
          {data.treatises[q.treatise].title}
        </button>
      </p>
      <h2>{nameOf(q)}</h2>
      {q.title && <p className="side__about">{q.question}</p>}
      <h3>Readings</h3>
      <ul className="side__list side__list--leaves">
        {q.readings.map((r) => (
          <li key={r.question} data-state={r.state}>
            <Leaf />
            <span>
              {r.href ? (
                <Link href={r.href} prefetch={false}>
                  {r.question}
                </Link>
              ) : (
                r.question
              )}
              {r.state !== "written" && <em>to come</em>}
            </span>
          </li>
        ))}
      </ul>
      <p className="side__go">
        <Link className="btn" href={`/inquiry/${q.id}`} prefetch={false}>
          About this inquiry
        </Link>
        <button type="button" className="btn btn--quiet" onClick={() => around(middle === index ? null : index)}>
          {middle === index ? "Turn it back" : "Put it in the middle"}
        </button>
      </p>
      {ideas.length > 0 && (
        <>
          <h3>Ideas that pass through</h3>
          <p className="side__row">
            {ideas.map((i) => (
              <button key={i} type="button" data-sun onClick={() => show({ type: "idea", index: i })}>
                {data.ideas[i].title}
              </button>
            ))}
          </p>
        </>
      )}
      {ties.map(([title, list]) => list.length > 0 && <Some key={title} title={title} list={list} Inquiry={Inquiry} />)}
    </>
  );
}
type Chosen = Omit<SaidProps, "panel" | "home"> & { index: number };

/** A list that begins with a few. */
function Some({ title, list, Inquiry }: { title: string; list: { i: number; says?: string }[]; Inquiry(p: { i: number; says?: string }): ReactNode }) {
  const row = (t: { i: number; says?: string }) => <li key={t.i}>{Inquiry(t)}</li>;
  return (
    <>
      <h3>{title}</h3>
      <ul className="side__list">
        {list.slice(0, 6).map(row)}
      </ul>
      {list.length > 6 && (
        <details>
          <summary>The other {list.length - 6}</summary>
          <ul className="side__list">{list.slice(6).map(row)}</ul>
        </details>
      )}
    </>
  );
}

const Leaf = () => (
  <svg viewBox="-9 -28 18 28" width="10" height="16" aria-hidden="true">
    <path d="M0 -1A15 15 0 0 1 0 -27A15 15 0 0 1 0 -1Z" />
  </svg>
);
