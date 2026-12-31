import style from "./style.css?raw";
import math from "katex/dist/katex.min.css?raw";

// A reading can have its own typography, colours and even its own .stage.
// Keep both sizes of the planner on the same sheet, isolated from the page.
export function surface(host) {
  host.classList.add("light-now");
  const root = host.shadowRoot ?? host.attachShadow({ mode: "open" });
  const sheet = document.createElement("style");
  sheet.textContent = math.replace(/@font-face\s*\{[^}]*\}/g, "") + style;
  const container = document.createElement("div");
  container.className = "way-root";
  root.replaceChildren(sheet, container);
  return container;
}
