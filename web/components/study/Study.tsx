"use client";

import { usePathname } from "next/navigation";
import { useEffect, useState } from "react";
import { start } from "../../lib/account/sync";
import { settleDoor } from "../../lib/study/door";
import { gardenSpace, pageSpace, titleOf, type Garden, type Space } from "../../lib/study/space";
import { isRead, walked } from "../../lib/study/trail";
import { hasPencil } from "../../lib/study/tool";
import { whenPlaced } from "../../lib/study/quiet";
import { Layer } from "./parts";

/** Puts the writing layer over whatever page is open. A whiteboard and the desk have their own. */
export function Study() {
  const path = usePathname();
  const [over, set] = useState<{ path: string; space: Space; host: HTMLElement; title: string } | null>(null);
  useEffect(() => void settleDoor().finally(start), []);
  useEffect(() => {
    set(null);
    // The page of the day and the views are there to be moved about, not written on.
    if (path === "/" || /^\/(board|day|views|way)(\/|$)/.test(path) || path === "/desk" || path === "/account" || /^\/(offline|privacy|reports)$/.test(path)) return;
    let leave = () => {};
    let off = () => {};
    // After the page has been put in place, and its title with it.
    const wait = setTimeout(() => {
      const stage = document.querySelector<HTMLElement>(".crown__stage");
      const title = path === "/map" ? "The crown" : titleOf(document.querySelector("main h1")) || document.title;
      const lay = () => {
        if (stage) set({ path, title, host: stage, space: gardenSpace(stage, () => (window as unknown as { crown?: Garden }).crown) });
        else set({ path, title, host: document.body, space: pageSpace(document.body) });
      };
      // Whoever has a pencil may write at once. For the others the page comes first.
      if (hasPencil()) lay();
      else off = whenPlaced(lay);
      if (isRead(path)) leave = walked(path, title);
    }, 80);
    return () => {
      clearTimeout(wait);
      off();
      leave();
    };
  }, [path]);
  if (!over || over.path !== path) return null;
  // The crown stood on the first page once, and what is written on it is still kept under that name.
  return <Layer.Show key={path} id={path === "/map" ? "page:/" : `page:${path}`} title={over.title} space={over.space} host={over.host} />;
}
