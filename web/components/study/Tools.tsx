"use client";

import Link from "next/link";
import type { ReactNode } from "react";
import { INK } from "../../lib/study/ink";
import type { Ink } from "../../lib/study/store";
import { tools, useTools, type Tool } from "../../lib/study/tool";

const DRAW: Record<string, ReactNode> = {
  pen: <path d="M4 20l1.2-4.6L16.6 4a2 2 0 0 1 2.8 0l.6.6a2 2 0 0 1 0 2.8L8.6 18.8 4 20zM14.4 6.2l3.4 3.4" />,
  marker: <path d="M9 14.5l-2.5 2.6V20H11l1-1.5M9 14.5l6.4-9.3a1.6 1.6 0 0 1 2.3-.4l1.7 1.3a1.6 1.6 0 0 1 .3 2.3L12 18.5 9 14.5z" />,
  eraser: <path d="M8.5 19.5H20M13 5.5l5.5 5.5-7 7.5H8L4.5 15a1.5 1.5 0 0 1 0-2.1L13 5.5zM8.7 9.5l5.7 5.7" />,
  hand: <path d="M12 3v18M3 12h18M12 3l-2.5 2.5M12 3l2.5 2.5M12 21l-2.5-2.5M12 21l2.5-2.5M3 12l2.5-2.5M3 12l2.5 2.5M21 12l-2.5-2.5M21 12l-2.5 2.5" />,
  comment: <path d="M5 5h14a1.5 1.5 0 0 1 1.5 1.5v8A1.5 1.5 0 0 1 19 16h-7l-4.5 4V16H5a1.5 1.5 0 0 1-1.5-1.5v-8A1.5 1.5 0 0 1 5 5zM8 9h8M8 12h5" />,
  text: <path d="M5 7V5h14v2M12 5v14M9 19h6" />,
  board: <path d="M4 5.5h16v11H4zM12 16.5V20M8.5 20h7M8 12.5c1.5-4 3 1 4.5-1.5S15 10 16 9" />,
  link: <path d="M10 14a4 4 0 0 0 5.7 0l3-3A4 4 0 0 0 13 5.3l-1 1M14 10a4 4 0 0 0-5.7 0l-3 3A4 4 0 0 0 11 18.7l1-1" />,
  object: <path d="M12 3.5l7.5 4.2v8.6L12 20.5l-7.5-4.2V7.7zM4.5 7.7L12 12l7.5-4.3M12 12v8.5" />,
  undo: <path d="M8 5L4 9l4 4M4 9h10a5.5 5.5 0 0 1 0 11h-3" />,
  redo: <path d="M16 5l4 4-4 4M20 9H10a5.5 5.5 0 0 0 0 11h3" />,
  done: <path d="M5 12.5l4.5 4.5L19 7.5" />,
  clear: <path d="M5 7h14M9.5 7V4.5h5V7M7 7l.9 12.5h8.2L17 7M10.3 10.5v5.5M13.7 10.5v5.5" />,
  desk: <path d="M3 9h18M5 9v10M19 9v10M13 9v5h6M7 9V6h6v3" />,
};
const NAME: Record<Tool, string> = {
  pen: "Pencil",
  marker: "Highlighter",
  eraser: "Eraser, for ink and for things",
  hand: "Move about",
  comment: "Comment, on words or anywhere. Only you see it",
  text: "Type a note",
  board: "Place a whiteboard",
  link: "Place a link",
  object: "Place a live object",
};
const Icon = ({ name }: { name: string }) => (
  <svg viewBox="0 0 24 24" width="21" height="21" aria-hidden="true">
    {DRAW[name]}
  </svg>
);

/** The words the reader had selected before opening the case. */
function selected(): Range | null {
  const s = getSelection();
  return s?.rangeCount && !s.isCollapsed ? s.getRangeAt(0).cloneRange() : null;
}

/** The pencil case. Closed it is one button in the corner. */
export function Tools({ board, undo, redo, clear, written, ink }: { board?: boolean; clear: () => void; undo?: () => void; redo?: () => void; written: boolean; ink: Ink }) {
  const { on, tool } = useTools();
  if (!on && !board)
    return (
      <div className="case case--shut" data-study="">
        <button type="button" onClick={() => tools.set({ on: true, tool: "pen", chosen: selected() })} aria-label="Write on this page" title="Write on this page">
          <Icon name="pen" />
        </button>
      </div>
    );
  const pick = (t: Tool) => (
    <button key={t} type="button" aria-pressed={tool === t} aria-label={NAME[t]} title={NAME[t]} onClick={() => tools.set({ tool: t })}>
      <Icon name={t} />
    </button>
  );
  return (
    <div className="case" data-study="" role="toolbar" aria-label="Writing">
      <span>{(board ? (["hand", "pen", "marker", "eraser"] as const) : (["pen", "marker", "eraser"] as const)).map(pick)}</span>
      <span className="case__inks">
        {(Object.keys(INK) as Ink[]).map((i) => (
          <button key={i} type="button" aria-pressed={ink === i} aria-label={{ ink: "Black ink", canopy: "Green ink", clay: "Red ink" }[i]} onClick={() => tools.set({ ink: i, tool: tool === "marker" || tool === "comment" ? tool : "pen" })}>
            <i style={{ background: INK[i] }} />
          </button>
        ))}
      </span>
      <span>{(board ? (["text", "board", "link", "object"] as const) : (["comment", "text", "board", "link", "object"] as const)).map(pick)}</span>
      <span>
        <button type="button" disabled={!undo} onClick={undo} aria-label="Undo" title="Undo">
          <Icon name="undo" />
        </button>
        <button type="button" disabled={!redo} onClick={redo} aria-label="Redo" title="Redo">
          <Icon name="redo" />
        </button>
        <button type="button" disabled={!written} onClick={clear} aria-label={board ? "Clear this whiteboard" : "Clear this page of what you put on it"} title={board ? "Clear the whiteboard" : "Clear the page"}>
          <Icon name="clear" />
        </button>
      </span>
      {!board && (
        <span>
          {written && (
            <Link href="/desk" aria-label="Your desk" title="Your desk">
              <Icon name="desk" />
            </Link>
          )}
          <button type="button" onClick={() => tools.set({ on: false })} aria-label="Done writing" title="Done">
            <Icon name="done" />
          </button>
        </span>
      )}
    </div>
  );
}
