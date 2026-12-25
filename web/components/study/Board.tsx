"use client";

import Link from "next/link";
import { Mark } from "../Mark";
import { useCallback, useEffect, useMemo, useRef, useState } from "react";
import { boundsOf } from "../../lib/study/ink";
import { boardSpace, type Matrix, type Space } from "../../lib/study/space";
import { load, useAll, usePaper, type Paper } from "../../lib/study/store";
import { tools } from "../../lib/study/tool";
import { Layer } from "./Layer";

/** The places from which a whiteboard can be reached. */
export function placesOf(id: string, papers: Paper[]) {
  return papers.flatMap((p) => p.things.filter((t) => t.type === "board" && t.board === id).map((t) => ({ paper: p, quote: t.quote })));
}
/** Where a record is seen. What is written on the crown is kept as "page:/", from the time when the crown was the first page. */
export const hrefOf = (id: string) => (id.startsWith("board:") ? `/board/${id.slice(6)}` : id === "page:/" ? "/map" : id.replace(/^(page|kept):/, ""));

/** An endless whiteboard. */
export function Board({ id }: { id: string }) {
  const paperId = `board:${id}`;
  const stage = useRef<HTMLDivElement>(null);
  const [set, setSet] = useState<{ space: Space; view: Matrix; host: HTMLElement } | null>(null);
  const [paper, change] = usePaper(paperId, "Whiteboard");
  const papers = useAll();
  const from = useMemo(() => placesOf(paperId, papers ?? []), [paperId, papers]);

  const ground = useCallback((v: Matrix) => {
    const s = stage.current?.style;
    if (!s) return;
    // The dots keep a distance one can see: twice as far apart whenever they would crowd.
    let gap = 28 * v.k;
    while (gap < 18) gap *= 2;
    while (gap > 56) gap /= 2;
    s.backgroundSize = `${gap}px ${gap}px`;
    s.backgroundPosition = `${v.x}px ${v.y}px`;
  }, []);

  useEffect(() => {
    const host = stage.current!;
    let live = true;
    tools.set({ tool: "pen" });
    void load(paperId).then((p) => {
      if (!live) return;
      // One arrives with everything written in view.
      const r = host.getBoundingClientRect();
      const view: Matrix = { x: r.width / 2, y: r.height / 2, k: 1 };
      const b = boundsOf([...(p?.strokes ?? []), ...(p?.things ?? []).map((t) => ({ pts: [[t.x, t.y, 0], [t.x + (t.type === "object" ? 460 : 260), t.y + (t.type === "object" ? 380 : 90), 0]] as [number, number, number][] }))]);
      if (b) {
        view.k = Math.min(1, (r.width - 80) / Math.max(1, b.w), (r.height - 200) / Math.max(1, b.h));
        view.x = r.width / 2 - (b.x + b.w / 2) * view.k;
        view.y = r.height / 2 - (b.y + b.h / 2) * view.k;
      }
      ground(view);
      setSet({ view, host, space: boardSpace(host, view, ground) });
    });
    return () => void (live = false);
  }, [paperId, ground]);

  const up = paper?.parent ?? from.find((f) => f.paper.id.startsWith("page:"))?.paper.id;
  const above = papers?.find((p) => p.id === up);
  return (
    <main className="board">
      <header className="top">
        <Link href="/desk" className="top__home" aria-label="To your desk">
          <Mark />
          <span>Your desk</span>
        </Link>
        <nav className="crumbs" aria-label="Where you are">
          {above && (
            <>
              <Link href={hrefOf(above.id)}>{above.title}</Link>
              <i aria-hidden="true" />
            </>
          )}
          {paper && <input className="board__title" value={paper.title} aria-label="The name of this whiteboard" onChange={(e) => change((p) => ({ ...p, title: e.target.value }))} onFocus={(e) => e.target.select()} onKeyDown={(e) => e.key === "Enter" && e.currentTarget.blur()} />}
        </nav>
      </header>
      <div ref={stage} className="board__stage" data-ground="">
        {set && paper && <Layer key={paperId} id={paperId} title={paper.title} space={set.space} host={set.host} board />}
      </div>
    </main>
  );
}
