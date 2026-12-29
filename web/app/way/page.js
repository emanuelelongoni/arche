"use client";
import { useEffect, useRef } from "react";
import style from "./style.css?raw";
import math from "katex/dist/katex.min.css?raw";
import { AccountAccess } from "../../components/study/AccountAccess";
import { mountWay } from "./app.js";

export default function WayPage() {
  const host = useRef(null);
  useEffect(() => {
    const root = host.current.shadowRoot ?? host.current.attachShadow({ mode: "open" });
    // The host page loads the fonts. Keep the typography and controls local to this view.
    const sheet = document.createElement("style");
    sheet.textContent = math.replace(/@font-face\s*\{[^}]*\}/g, "") + style;
    root.replaceChildren(sheet);
    const container = document.createElement("div");
    container.className = "way-root";
    container.innerHTML =
      '<header id="top"></header><main id="main" tabindex="-1"><p class="wait">Fetching the library… <span id="got">0</span> kB</p></main>';
    root.append(container);
    return mountWay(container);
  }, []);
  return (
    <div ref={host}>
      <AccountAccess slot="account" />
      <p>Opening the library…</p>
      <a href="/library">Browse the catalogue</a>
    </div>
  );
}
