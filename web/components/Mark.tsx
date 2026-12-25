import Link from "next/link";
import type { ReactNode } from "react";
import { Own } from "./study/Own";

/** The leaf of design/brand/mark-laurel.svg, drawn small. */
export function Mark() {
  return (
    <svg viewBox="24 12 72 96" width="18" height="24" aria-hidden="true">
      <g transform="translate(60 60)" fill="none">
        <path d="M 0 -44 C 22 -36 32 -16 32 4 C 30 26 14 40 0 44 C -14 40 -30 26 -32 4 C -32 -16 -22 -36 0 -44 Z" fill="var(--canopy-tint)" stroke="var(--canopy)" strokeWidth="3" />
        <path d="M0 -42V42M0 -28C10 -22 18 -14 22 -4M0 -28C-10 -22 -18 -14 -22 -4M0 -6C14 0 22 8 25 16M0 -6C-14 0 -22 8 -25 16" stroke="var(--sage)" strokeWidth="2.4" />
      </g>
    </svg>
  );
}

export function Header({ children, home = "/" }: { children?: ReactNode; home?: string }) {
  return (
    <header className="top">
      <Link href={home} prefetch={false} className="top__home" aria-label="Archē, to the tree">
        <Mark />
        <span>Archē</span>
      </Link>
      {children}
      <Own />
    </header>
  );
}
