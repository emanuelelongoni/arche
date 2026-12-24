// Sets the short texts of a drill in the browser: paragraphs, emphasis and mathematics. It brings KaTeX
// with it, so it is loaded only when a drill is drawn there.
import katex from "katex";

const esc = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
const tex = (s: string, displayMode: boolean) => katex.renderToString(s, { displayMode, throwOnError: false, strict: "ignore" });

export function line(source: string): string {
  const math: string[] = [];
  // The stop after a formula stays on its line.
  const held = source.replace(/\$\$([\s\S]+?)\$\$|\$([^$]+?)\$([,.;:?)]*)/g, (_, display: string | undefined, inline: string | undefined, stop = "") => {
    math.push(display !== undefined ? tex(display, true) : stop ? `<span class="drill__hold">${tex(inline!, false)}${stop}</span>` : tex(inline!, false));
    return `@@${math.length - 1}@@`;
  });
  return esc(held)
    .replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>")
    .replace(/\*([^*]+)\*/g, "<em>$1</em>")
    .replace(/@@(\d+)@@/g, (_, i: string) => math[Number(i)]);
}

export const say = (source: string) =>
  source
    .trim()
    .split(/\n\s*\n/)
    .map((p) => `<p>${line(p)}</p>`)
    .join("");
