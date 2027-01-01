import Link from "next/link";
import type { ReactNode } from "react";
import { GoTo } from "./GoTo";
import { AccountAccess } from "./study/AccountAccess";
import { Own } from "./study/Own";

/** The path of a labyrinth, which is also a tree: design/brand/mark.svg, made by make.mjs there. */
export function Mark() {
  return (
    <svg viewBox="-3 -4.4 7 7" width="27" height="27" aria-hidden="true">
      <path
        d="M-0.5 2.2L-0.5 1A0.5 0.5 0 0 0 -1 0.5A1.5 1.5 0 0 1 -2.5 -1A3 3 0 0 1 3.5 -1A2.5 2.5 0 0 1 1 1.5A0.5 0.5 0 0 1 0.5 1A0.5 0.5 0 0 1 1 0.5A1.5 1.5 0 0 0 2.5 -1A2 2 0 0 0 -1.5 -1A0.5 0.5 0 0 0 -1 -0.5A0.5 0.5 0 0 0 -0.5 -1A1 1 0 0 1 1.5 -1A0.5 0.5 0 0 1 1 -0.5A0.5 0.5 0 0 1 0.5 -1"
        fill="none"
        stroke="var(--sign)"
        strokeWidth="0.56"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
      <circle cx="0.5" cy="-1" r="0.42" fill="var(--fruit)" />
    </svg>
  );
}

/** One masthead. A page's own controls live with its content below it. */
export function Header({ children, map, way, immersive }: { children?: ReactNode; map?: string; way?: boolean; immersive?: boolean }) {
  const logo = <><Mark /><i>Archē</i></>;
  return (
    <>
      <header className={immersive ? "top masthead immersive" : "top masthead"}>
        {way ? <a href="#start" className="top__home" aria-label="Archē, to the start">{logo}</a> :
          <Link href="/" prefetch={false} className="top__home" aria-label="Archē, to the front page">{logo}</Link>}
        <GoTo map={map ?? "/map"} way={way} bare={immersive} />
        {!immersive && <AccountAccess />}
      </header>
      {!immersive && children && (
        <div className="page-tools">
          {children}
          {map && <><Link href={map} prefetch={false} className="top__map">Map</Link><Own /></>}
        </div>
      )}
    </>
  );
}

/** Actions on one work, grouped with its title rather than the site links. */
export function TextTools({ children, map, path }: { children?: ReactNode; map: string; path?: string }) {
  return (
    <div className="page-tools text-tools">
      {children}
      {path && <a className="top__map" href={path} aria-label="How to get here">Path</a>}
      <Link href={map} prefetch={false} className="top__map">Map</Link>
      <Own />
    </div>
  );
}
