"use client";

import { useEffect } from "react";
import { hasPencil } from "../lib/study/tool";
import { unveil } from "../lib/study/quiet";

/* A long reading has tens of thousands of small boxes, nearly all of them formulas, and a weak phone needs seconds to
   place them. So on a narrow screen the parts further down stay veiled (`content-visibility` in reading.css) until the
   page is there, and are then unveiled a few at a time. Afterwards everything has its true height, which the pencil
   and the links within the page rely on.

   The veil is put on by this script, while the page arrives, so that without scripts nothing is ever veiled. It is left
   off where the reader does not begin at the top, and in browsers that would not hold the place when something above
   it changes its height. */
const SCRIPT = `(function(){try{
var n=performance.getEntriesByType("navigation")[0];
if(!location.hash&&n&&n.type==="navigate"&&matchMedia("(max-width:999px)").matches&&CSS.supports("overflow-anchor","auto")&&CSS.supports("content-visibility","auto"))document.documentElement.dataset.veil=""
}catch(e){}})()`;

export function Veil() {
  useEffect(() => unveil(hasPencil()), []);
  return <script dangerouslySetInnerHTML={{ __html: SCRIPT }} />;
}
