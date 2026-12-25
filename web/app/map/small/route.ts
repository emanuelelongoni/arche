import { crownData } from "../../../lib/crown/data";

export const dynamic = "force-static";

/** The crown as a small picture, for the front page: the branches, and a leaf for each inquiry. */
export function GET() {
  const { inquiries, home } = crownData();
  const [W, H] = [500, 280];
  const branches: string[] = [];
  const leaves: string[] = [];
  inquiries.forEach((q, i) => {
    const [x, y] = [home.x[i] * W, home.y[i] * H];
    const p = home.parent[i];
    if (p >= 0 && p !== i) {
      const [a, b] = [home.x[p] * W, home.y[p] * H];
      branches.push(`M${x.toFixed()} ${y.toFixed()}Q${(a * 0.84).toFixed()} ${(b * 0.82).toFixed()} ${a.toFixed()} ${b.toFixed()}`);
    }
    const written = q.readings.some((r) => r.state === "written");
    const turn = (Math.atan2(y, x) * 180) / Math.PI + 90 + (i % 2 ? 34 : -34);
    leaves.push(`<use href="#${written ? "w" : "p"}" transform="translate(${x.toFixed()} ${y.toFixed()})rotate(${turn.toFixed()})"/>`);
  });
  const leaf = (id: string, l: number, light: string, dark: string) => {
    const r = (l / Math.sqrt(3)).toFixed(1);
    return `<g id="${id}"><path d="M0 0A${r} ${r} 0 0 1 0 ${-l}A${r} ${r} 0 0 1 0 0Z" fill="${light}"/><path d="M0 0A${r} ${r} 0 0 0 0 ${-l}Z" fill="${dark}"/></g>`;
  };
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="-520 -300 1040 600"><defs>${leaf("w", 22, "#4A6B3F", "#2F4527")}${leaf("p", 16, "#DDE7CD", "#CBD9B8")}</defs><path d="${branches.join("")}" stroke="#80A26B" stroke-opacity=".45" stroke-width="1.2" fill="none"/>${leaves.join("")}<circle r="6" fill="#2F4527"/></svg>`;
  return new Response(svg, { headers: { "content-type": "image/svg+xml" } });
}
