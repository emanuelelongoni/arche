import type { ReactNode } from "react";
import type { P2 } from "../lin-shared/sheet";
import { to } from "../lin-shared/sheet";
import "./parts.css";

/** What is drawn here ends where the sheet ends. */
export const Within = ({ children }: { children: ReactNode }) => (
  <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
    {children}
  </svg>
);
/** The parallelogram with the sides v and w at (0, 0). */
export const Slab = ({ v, w, s, kind }: { v: P2; w: P2; s: number; kind: "a" | "b" | "c" }) => <path className={`slab slab-${kind}`} d={`M${to([0, 0], s)}L${to(v, s)}L${to([v[0] + w[0], v[1] + w[1]], s)}L${to(w, s)}Z`} />;

/** What a click does, for a part of a drawing, by key as well. */
export const press = (f: () => void) => ({
  role: "button",
  tabIndex: 0,
  onClick: f,
  onKeyDown: (e: React.KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    f();
  },
});

/** A sentence in which *v* stands for a letter in italics. */
export const say = (text: string) => text.split("*").map((t, i) => (i % 2 ? <i key={i}>{t.replaceAll("\u2217", "*")}</i> : t.replaceAll("\u2217", "*")));
