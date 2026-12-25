"use client";

import { usePathname } from "next/navigation";
import { useEffect, useState } from "react";
import { start } from "../../lib/account/sync";
import { gardenSpace, pageSpace, titleOf, type Garden, type Space } from "../../lib/study/space";
import { Layer } from "./Layer";

/** Puts the writing layer over whatever page is open. A whiteboard and the desk have their own. */
export function Study() {
  const path = usePathname();
  const [over, set] = useState<{ path: string; space: Space; host: HTMLElement; title: string } | null>(null);
  useEffect(start, []);
  useEffect(() => {
    set(null);
    if (path.startsWith("/board/") || path === "/desk" || path === "/account") return;
    // After the page has been put in place, and its title with it.
    const wait = setTimeout(() => {
      const stage = document.querySelector<HTMLElement>(".crown__stage");
      const title = path === "/" ? "The crown" : titleOf(document.querySelector("main h1")) || document.title;
      if (stage) set({ path, title, host: stage, space: gardenSpace(stage, () => (window as unknown as { crown?: Garden }).crown) });
      else set({ path, title, host: document.body, space: pageSpace(document.body) });
    }, 80);
    return () => clearTimeout(wait);
  }, [path]);
  if (!over || over.path !== path) return null;
  return <Layer key={path} id={`page:${path}`} title={over.title} space={over.space} host={over.host} />;
}
