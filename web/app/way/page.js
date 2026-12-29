"use client";
import { useEffect, useRef } from "react";
import { surface } from "./surface.js";
import { Header } from "../../components/Mark";
import { mountWay } from "./app.js";

export default function WayPage() {
  const host = useRef(null);
  useEffect(() => {
    const container = surface(host.current);
    container.innerHTML =
      '<main id="main" tabindex="-1"><p class="wait">Fetching the library… <span id="got">0</span> kB</p></main>';
    return mountWay(container);
  }, []);
  return (
    <>
      <Header way />
      <div ref={host}>
        <p>Opening the library…</p>
        <a href="/library">Browse the catalogue</a>
      </div>
    </>
  );
}
