"use client";

import Link from "next/link";
import { useRouter } from "next/navigation";
import { useCallback, useEffect, useMemo, useRef, useState, type KeyboardEvent, type ReactNode } from "react";
import { Header } from "./Mark";
import { PlantEngine, type Place, type Spot } from "../lib/plant/engine";
import type { View } from "../lib/plant/flight";
import { layoutPlant, type PlantIn, type Scene } from "../lib/plant/layout";
import { KEY, SHAPES, lookOf } from "../lib/plant/paint";

const round = (n: number, d: number) => Number(n.toFixed(d));

/** The view as a query: where in which inquiry, and how near (0 a tree, 1 a canopy, 2 a plant; less than 0 toward the garden). */
function toQuery(e: PlantEngine, v: View): string {
  const home = e.home();
  if (Math.abs(Math.log(v.k / home.k)) < 0.05 && Math.hypot(v.x - home.x, v.y - home.y) * v.k < 30) return "";
  let near = 0;
  let best = Infinity;
  e.scene.canopies.forEach((c, i) => {
    const d = Math.hypot(c.centre.x - v.x, c.centre.y - v.y);
    if (d < best) {
      best = d;
      near = i;
    }
  });
  const c = e.scene.canopies[near];
  const z = v.k < e.kMid ? Math.log(v.k / e.kFar) / Math.log(e.kMid / e.kFar) : 1 + Math.log(v.k / e.kMid) / Math.log(e.kNear / e.kMid);
  return `?${new URLSearchParams({ in: c.name, x: String(round(v.x - c.centre.x, 1)), y: String(round(v.y - c.centre.y, 1)), z: String(round(z, 3)) })}`;
}

function fromQuery(e: PlantEngine, search: string): { view: View; focus: Spot | null } {
  const q = new URLSearchParams(search);
  const at = q.get("at");
  if (at) {
    const dev = e.scene.devs.findIndex((d) => d.dev === at);
    if (dev >= 0) return { view: e.viewOf({ type: "dev", index: dev }), focus: { type: "dev", index: dev } };
    const leaf = e.scene.leaves.findIndex((l) => l.id === at);
    if (leaf >= 0) return { view: e.viewOf({ type: "leaf", index: leaf }), focus: { type: "leaf", index: leaf } };
  }
  const tree = e.scene.trees.findIndex((t) => t.name === q.get("in"));
  if (tree >= 0) return { view: e.viewOf({ type: "tree", index: tree }), focus: null };
  const canopy = e.scene.canopies.findIndex((c) => c.name === q.get("in"));
  if (canopy >= 0) {
    const c = e.scene.canopies[canopy];
    const z = Number(q.get("z") ?? NaN);
    if (!q.has("x") || !Number.isFinite(z)) return { view: e.viewOf({ type: "canopy", index: canopy }), focus: null };
    const k = z < 1 ? e.kFar * (e.kMid / e.kFar) ** z : e.kMid * (e.kNear / e.kMid) ** (z - 1);
    return { view: { x: c.centre.x + (Number(q.get("x")) || 0), y: c.centre.y + (Number(q.get("y")) || 0), k }, focus: null };
  }
  return { view: e.home(), focus: null };
}

/** The window in steps, so that dragging its edge does not lay the plant out at every pixel. */
function sizeOf(el: HTMLElement, tall: boolean): [number, number] {
  const r = el.getBoundingClientRect();
  return tall ? [Math.round(r.width), Math.floor(r.height / 60) * 60] : [Math.max(640, Math.floor(r.width / 40) * 40), Math.max(480, Math.floor(r.height / 30) * 30)];
}

const KIND = { need: "Needed", comparison: "A comparison, not a need" };

function nameOf(scene: Scene, s: Spot): string {
  if (s.type === "tree") return `${scene.trees[s.index].title}. ${scene.trees[s.index].line}. Press Enter to go in.`;
  if (s.type === "shelf") return `${scene.trees[s.index].chapters!.label}. Press Enter to open.`;
  if (s.type === "root") {
    const o = scene.roots[s.index];
    return `A root from ${scene.canopies[o.from].title} to ${scene.canopies[o.to].title}. ${KIND[o.kind]}. ${o.spoken}`;
  }
  if (s.type === "canopy") return `${scene.canopies[s.index].title}. ${scene.canopies[s.index].question} Press Enter to go in.`;
  if (s.type === "dev") {
    const d = scene.devs[s.index];
    if (d.gathered) return `${d.question} Gathered, not yet written: ${d.leaves[1] - d.leaves[0]} atoms. Press Enter to go in, and again for its page.`;
    return d.dev ? `${d.question} ${d.role === "spine" ? "On the spine." : "Off the spine."} Press Enter to go in, and again to read.` : `${d.handle.replaceAll("-", " ")}. Planned, not written.`;
  }
  const l = scene.leaves[s.index];
  return `${l.name}, ${l.kind.replaceAll("-", " ")}. Press Enter to read.`;
}

export function Plant({ data, children }: { data: PlantIn; children: ReactNode }) {
  const canvas = useRef<HTMLCanvasElement>(null);
  const words = useRef<HTMLDivElement>(null);
  const engine = useRef<PlantEngine | null>(null);
  const router = useRouter();
  const [place, setPlace] = useState<Place>({ level: 3, tree: null, inquiry: null, dev: null });
  const [spoken, setSpoken] = useState("");
  const [listed, setListed] = useState(false);
  const [root, setRoot] = useState<number | null>(null);
  const [ready, setReady] = useState(false);
  const scenes = useMemo(() => new Map<string, Scene>(), []);

  useEffect(() => {
    let stop = () => {};
    let laid = "";
    let wait = 0;
    const still = window.matchMedia("(prefers-reduced-motion: reduce)");
    const upright = window.matchMedia("(max-width: 720px) and (orientation: portrait)");
    const start = () => {
      const search = !engine.current ? window.location.search : toQuery(engine.current, engine.current.view);
      stop();
      const tall = upright.matches;
      const size = sizeOf(canvas.current!, tall);
      laid = size.join();
      let scene = scenes.get(laid);
      if (!scene) scenes.set(laid, (scene = layoutPlant(data, { tall, w: size[0], h: size[1] })));
      const made = scene;
      const e = new PlantEngine(canvas.current!, words.current!, scene, still.matches, {
        onPlace: setPlace,
        onSettle: (v) => window.history.replaceState(window.history.state, "", `/${toQuery(e, v)}`),
        onFocus: (s) => setSpoken(s ? nameOf(made, s) : ""),
        onRoot: setRoot,
        open: (href, newTab) => {
          if (newTab) window.open(href, "_blank", "noopener");
          else {
            window.history.replaceState(window.history.state, "", `/${toQuery(e, e.view)}`);
            router.push(href);
          }
        },
      });
      engine.current = e;
      const from = fromQuery(e, search);
      e.jump(from.view);
      if (from.focus) e.setFocus(from.focus);
      setReady(true);
      document.fonts.ready.then(() => engine.current === e && e.measure());
      // For measuring frame times from outside; harmless otherwise.
      (window as unknown as { plant?: PlantEngine }).plant = e;
      stop = () => e.destroy();
    };
    // The opened sheets are laid out for the size of the window; a small change of it changes nothing.
    const resized = () => {
      window.clearTimeout(wait);
      wait = window.setTimeout(() => canvas.current && sizeOf(canvas.current, upright.matches).join() !== laid && start(), 250);
    };
    start();
    window.addEventListener("resize", resized);
    still.addEventListener("change", start);
    upright.addEventListener("change", start);
    return () => {
      window.clearTimeout(wait);
      window.removeEventListener("resize", resized);
      still.removeEventListener("change", start);
      upright.removeEventListener("change", start);
      stop();
      engine.current = null;
    };
  }, [data, router, scenes]);

  const keys = useCallback((ev: KeyboardEvent) => {
    const e = engine.current;
    if (!e || ev.metaKey || ev.ctrlKey || ev.altKey) return;
    const arrow = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[ev.key];
    if (arrow) e.step(arrow[0], arrow[1]);
    else if (ev.key === "Enter") e.enterFocus();
    else if (ev.key === "Escape") e.out();
    else return;
    ev.preventDefault();
  }, []);

  useEffect(() => {
    const esc = (ev: globalThis.KeyboardEvent) => {
      if (ev.key !== "Escape" || ev.defaultPrevented) return;
      if (listed) setListed(false);
      else engine.current?.out();
    };
    window.addEventListener("keydown", esc);
    return () => window.removeEventListener("keydown", esc);
  }, [listed]);

  const inquiry = place.inquiry === null ? null : data.inquiries[place.inquiry];
  const dev = place.dev === null ? null : engine.current?.scene.devs[place.dev];
  const tree = place.tree === null ? null : data.trees[place.tree];
  // From the garden, the way to the chapters of whichever tree has them.
  const chapters = place.level === 3 ? data.trees.find((t) => t.chapters)?.chapters : place.level === 2 ? tree?.chapters : null;
  const strand = root === null ? null : engine.current?.scene.roots[root];
  const titleOf = (canopy: number) => engine.current?.scene.canopies[canopy].title;

  return (
    <div className="plant">
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          {tree && (
            <>
              <button type="button" onClick={() => engine.current?.flyTo(engine.current.home())}>
                All
              </button>
              <i aria-hidden="true" className={inquiry ? "crumbs__last" : undefined} />
              <button type="button" className={inquiry ? "crumbs__last" : undefined} aria-current={inquiry ? undefined : "true"} onClick={() => engine.current?.enter({ type: "tree", index: place.tree! })}>
                {tree.title}
              </button>
            </>
          )}
          {inquiry && (
            <>
              <i aria-hidden="true" />
              <button type="button" aria-current={dev ? undefined : "true"} onClick={() => engine.current?.enter({ type: "canopy", index: place.inquiry! })}>
                {inquiry.title}
              </button>
            </>
          )}
          {dev && (
            <>
              <i aria-hidden="true" className="crumbs__last" />
              <span className="crumbs__last">{dev.question}</span>
            </>
          )}
        </nav>
        <div className="top__side">
          <div className="go" hidden={listed || (place.level > 1 && !chapters)}>
            {place.level === 0 && dev?.dev ? (
              <button type="button" className="btn btn--primary" onClick={(ev) => engine.current?.open(`/read/${dev.dev}`, ev.metaKey)}>
                {dev.gathered ? "Read its atoms" : "Read this development"}
              </button>
            ) : inquiry ? (
              <button type="button" className="btn" onClick={(ev) => engine.current?.open(`/inquiry/${inquiry.name}`, ev.metaKey)}>
                About this inquiry
              </button>
            ) : chapters ? (
              <Link className="btn" href={chapters.href}>
                {chapters.label}
              </Link>
            ) : null}
          </div>
          <button type="button" className="btn btn--quiet" aria-expanded={listed} onClick={() => setListed(!listed)}>
            {listed ? "As a plant" : "As a list"}
          </button>
        </div>
      </Header>

      <div className="plant__stage" data-ready={ready}>
        <canvas ref={canvas} tabIndex={0} role="application" aria-roledescription="plant" aria-label="A garden of trees, one for each subject, with inquiries, developments and atoms, and roots between the trees. Arrow keys move, Enter goes in, Escape goes out. The same content follows as a list." onKeyDown={keys} onBlur={() => engine.current?.setFocus(null)} />
        <div ref={words} className="plant__words" aria-hidden="true" />
      </div>
      <p className="sr" aria-live="polite">{spoken}</p>

      {/* What a root says. The live line above says it to those who do not see it. */}
      <aside className="told" data-on={!!strand && !listed} aria-hidden="true">
        {strand && (
          <>
            <p className="told__ends">
              {titleOf(strand.from)}
              <i />
              {titleOf(strand.to)}
              <span className="tag">{KIND[strand.kind].toLowerCase()}</span>
            </p>
            <p dangerouslySetInnerHTML={{ __html: strand.reason }} />
          </>
        )}
      </aside>

      <ul className="key" data-on={place.level === 0 && !listed} aria-label="Kinds of leaf">
        {KEY.map(({ kind, name }) => {
          const l = lookOf(kind);
          const v = (t: string | null) => (t ? `var(--${{ deep: "canopy-deep", tint: "canopy-tint", spring: "mastery-learning" }[t] ?? t})` : "none");
          return (
            <li key={kind}>
              <svg viewBox="-12 -21 24 24" width="17" height="17" aria-hidden="true">
                <path d={SHAPES[l.shape]} transform={`scale(${18 * l.wide * l.long * 1.1} ${18 * l.long})`} fill={v(l.fill)} stroke={v(l.line)} strokeWidth="1.3" vectorEffect="non-scaling-stroke" />
              </svg>
              {name}
            </li>
          );
        })}
      </ul>

      <section className="listing" data-on={listed} aria-label="The same as a list" onFocus={() => setListed(true)}>
        {children}
      </section>
    </div>
  );
}
