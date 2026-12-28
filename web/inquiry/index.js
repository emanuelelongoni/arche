// Puts a piece of an inquiry on its page. What it is made of is fetched only when its page is opened.
import shared from "./piece.css?raw";
import katex from "../node_modules/katex/dist/katex.min.css?raw";

const PIECES = import.meta.glob("../../library/inquiries/*/pieces.js");
const STYLES = import.meta.glob("../../library/inquiries/*/style.css", { query: "?raw", import: "default" });
/** The letters of KaTeX are declared by the page. */
const LETTERS = katex.replace(/@font-face\{[^}]*\}/g, "");
const HOST = ":host{display:block}.body>*{margin-inline:auto}.body>.piece{margin-block:0}";

/** The styles count in rem of 16 pixels, and the site has another size of letters at its root. */
const sheet = (css) => {
  const s = new CSSStyleSheet();
  s.replaceSync(css.replace(/([\d.]+)rem\b/g, (_, n) => `${n * 16}px`));
  return s;
};
let common;

/**
 * Draws the piece `piece` of the inquiry `name` into `host`. It stands in a shadow tree, so that the short class names
 * of thirty inquiries and those of the site never meet.
 */
export async function draw(host, name, piece) {
  const at = (f) => `../../library/inquiries/${name}/${f}`;
  const [{ pieces }, own] = await Promise.all([PIECES[at("pieces.js")](), STYLES[at("style.css")]()]);
  if (host.shadowRoot || !host.isConnected) return;
  const root = host.attachShadow({ mode: "open" });
  common ??= sheet(LETTERS + shared + HOST);
  root.adoptedStyleSheets = [common, sheet(own)];
  const body = document.createElement("div");
  const box = document.createElement("figure");
  body.className = "body";
  box.className = `piece piece--${piece}`;
  body.append(box);
  root.append(body);
  pieces[piece](box);
}
