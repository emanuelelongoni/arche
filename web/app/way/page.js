"use client";
import { useEffect, useRef } from "react";
import { surface } from "./surface.js";
import { AccountAccess } from "../../components/study/AccountAccess";
import { mountWay } from "./app.js";

export default function WayPage() {
  const host = useRef(null);
  useEffect(() => {
    const container = surface(host.current);
    container.innerHTML =
      '<header id="top"></header><main id="main" tabindex="-1"><p class="wait">Fetching the library… <span id="got">0</span> kB</p></main>';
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
