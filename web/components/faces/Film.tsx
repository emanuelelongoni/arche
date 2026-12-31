"use client";

import { useEffect, useRef, useState } from "react";
import type { Entry, FilmData, FilmPart, FilmRow } from "../../lib/faces/data";
import { Card, data, onWidth, useData } from "./parts";
import "./film.css";

const FAMILY = '"Newsreader Cut", "Newsreader Fallback", Georgia, serif';
const [TEXT, BOLD, LARGE] = [`400 16px ${FAMILY}`, `600 16px ${FAMILY}`, `400 100px ${FAMILY}`];
const GROUND = "#1026c9";
const LEAD = 1.22;

const titleOf = (row: FilmRow) => (typeof row === "string" ? row : row[1]);

/** A run of words at `x` on its line: the row it belongs to, whether it names a family, and whether it is false. */
type Run = [x: number, words: string, row: number, bold: boolean, struck: boolean];
interface Line {
  x: number;
  y: number;
  height: number;
  runs?: Run[];
  /** The name of a subject, with its size. */
  large?: { size: number; words: string };
}

/** The sheet: lays the rows out in columns, draws them, draws them again under the glass, and finds what is under a point. */
function makeSheet({ rows }: FilmData, sheet: HTMLCanvasElement, lens: HTMLCanvasElement) {
  // The letters are cut for their size, so small print is measured and drawn at 16 px and then shrunk.
  const pen = document.createElement("canvas").getContext("2d")!;
  const widths = new Map<string, number>();
  const wide = (words: string, font: string, size: number) => {
    const key = font + words;
    let w = widths.get(key);
    if (w === undefined) {
      pen.font = font;
      widths.set(key, (w = pen.measureText(words).width / size));
    }
    return w;
  };
  let lines: Line[] = [];
  let [W, H, size, column, R, zoom, dots] = [0, 0, 1, 0, 0, 1, 1];

  /** All rows in one long column. */
  function flow(size: number, column: number) {
    const out: Line[] = [];
    let [x, y] = [0, 0];
    let runs: Run[] = [];
    const space = wide(" ", TEXT, 16) * size;
    const turn = () => {
      if (runs.length) {
        out.push({ x: 0, y, height: size * LEAD, runs });
        y += size * LEAD;
      }
      [runs, x] = [[], 0];
    };
    rows.forEach((row, i) => {
      if (typeof row !== "string" && row[0] === 0) {
        turn();
        const large = Math.min(column / wide(row[1], LARGE, 100), column / 3.2);
        y += large * 0.12;
        out.push({ x: 0, y, height: large * 0.98, large: { size: large, words: row[1] } });
        y += large * 0.98;
        return;
      }
      const [bold, struck] = [typeof row !== "string" && row[0] === 1, typeof row !== "string" && row[0] === 2];
      let [said, from] = ["", x];
      for (const word of titleOf(row).split(" ")) {
        const w = wide(word, bold ? BOLD : TEXT, 16) * size;
        if (x > 0 && x + w > column) {
          if (said) runs.push([from, said, i, bold, struck]);
          turn();
          [said, from] = ["", 0];
        }
        said = said ? `${said} ${word}` : word;
        x += w + space;
      }
      runs.push([from, said, i, bold, struck]);
      x += size * 0.9;
    });
    turn();
    return { out, height: y };
  }
  function paint(g: CanvasRenderingContext2D, some: Line[]) {
    let font = "";
    const put = (f: string, base: number, size: number, words: string, x: number, y: number) => {
      if (f !== font) g.font = font = f;
      g.save();
      g.translate(x, y);
      g.scale(size / base, size / base);
      g.fillText(words, 0, 0);
      g.restore();
    };
    for (const l of some) {
      if (l.large) put(LARGE, 100, l.large.size, l.large.words, l.x - l.large.size * 0.03, l.y + l.large.size * 0.76);
      for (const [x, words, , bold, struck] of l.runs ?? []) {
        put(bold ? BOLD : TEXT, 16, size, words, l.x + x, l.y + size * 0.95);
        if (struck) g.fillRect(l.x + x, l.y + size * 0.68, wide(words, TEXT, 16) * size, size * 0.07);
      }
    }
  }
  return {
    get now() {
      return { W, H, R, zoom, line: size * LEAD };
    },
    lay(width: number) {
      W = width;
      const phone = innerWidth < 700;
      const columns = phone ? 3 : innerWidth < 1100 ? 6 : 9;
      const gap = phone ? 6 : 12;
      column = (W - gap * (columns - 1)) / columns;
      const height = phone ? 620 : Math.max(700, Math.min(innerHeight * 1.05, 1100));
      // The largest print with which all of it fits.
      let [low, high] = [0.3, 8];
      for (let i = 0; i < 10; i++) {
        const mid = (low + high) / 2;
        if (flow(mid, column).height / columns > height * 0.985) high = mid;
        else low = mid;
      }
      size = low;
      const { out, height: long } = flow(size, column);
      const each = long / columns + size;
      let [c, top] = [0, 0];
      for (const l of out) {
        if (l.y + l.height - top > each && c < columns - 1) [c, top] = [c + 1, l.y];
        l.x = c * (column + gap);
        l.y -= top;
      }
      lines = out;
      H = Math.max(...lines.map((l) => l.y + l.height));
      dots = Math.min(devicePixelRatio || 1, 3);
      [sheet.width, sheet.height] = [W * dots, H * dots];
      [sheet.style.width, sheet.style.height] = [`${W}px`, `${H}px`];
      const g = sheet.getContext("2d")!;
      g.scale(dots, dots);
      g.fillStyle = "#fff";
      paint(g, lines);
      R = phone ? Math.min(136, W * 0.37) : Math.min(210, W * 0.17);
      zoom = (phone ? 16 : 19) / size;
      lens.width = lens.height = R * 2 * dots;
    },
    magnify(x: number, y: number) {
      const g = lens.getContext("2d")!;
      const r = R / zoom;
      g.setTransform(dots, 0, 0, dots, 0, 0);
      g.fillStyle = "#fff";
      g.fillRect(0, 0, R * 2, R * 2);
      g.setTransform(dots * zoom, 0, 0, dots * zoom, dots * (R - x * zoom), dots * (R - y * zoom));
      g.fillStyle = GROUND;
      paint(g, lines.filter((l) => l.y < y + r && l.y + l.height > y - r && l.x < x + r && l.x + column > x - r));
    },
    /** The row of the title at a point, or the one next to it on its line. */
    at(x: number, y: number): number | null {
      let [best, far] = [null as number | null, Infinity];
      for (const l of lines) {
        if (!l.runs || y < l.y || y >= l.y + l.height || x < l.x - 6 || x >= l.x + column + 6) continue;
        for (const [from, words, row, bold] of l.runs) {
          if (bold) continue;
          const a = l.x + from;
          const off = Math.max(0, a - x, x - a - wide(words, TEXT, 16) * size);
          if (off < far) [best, far] = [row, off];
        }
      }
      return best;
    },
    /** The middle of the line nearest to a point, so that the glass does not begin between two. */
    onLine(x: number, y: number) {
      const near = lines.filter((l) => l.runs && x >= l.x && x < l.x + column).sort((a, b) => Math.abs(a.y - y) - Math.abs(b.y - y))[0];
      return near ? near.y + near.height / 2 : y;
    },
  };
}

/** The whole catalogue on one sheet of film, and a glass to read it with. */
export default function Film() {
  const film = useData<FilmData>("film");
  const box = useRef<HTMLDivElement>(null);
  const sheet = useRef<HTMLCanvasElement>(null);
  const glass = useRef<HTMLDivElement>(null);
  const lens = useRef<HTMLCanvasElement>(null);
  const [card, setCard] = useState<{ entry: Entry; keys: boolean } | null>(null);
  const [under, setUnder] = useState("");

  useEffect(() => {
    if (!film) return;
    let here = true;
    let leave = () => {};
    const { rows, each } = film;
    // The number of each entry: rows that name a subject or a family are none.
    let n = -1;
    let asked = 0;
    const number = rows.map((r) => (typeof r === "string" || r[0] === 2 ? ++n : -1));
    const open = async (row: number | null, keys: boolean) => {
      if (row === null) return;
      const i = number[row];
      const mine = ++asked;
      const part = await data<FilmPart>(`film-${Math.floor(i / each)}`).catch(() => null);
      if (!part || !here || mine !== asked) return;
      const [id, kind, gist] = part[i % each];
      setCard({ entry: { id, kind, gist, title: titleOf(rows[row]) }, keys });
    };
    const start = () => {
      const [room, ring] = [box.current!, glass.current!];
      const s = makeSheet(film, sheet.current!, lens.current!);
      let [x, y] = [0, 0];
      const look = () => {
        const { W, H, R } = s.now;
        [x, y] = [Math.max(0, Math.min(W, x)), Math.max(0, Math.min(H, y))];
        ring.style.transform = `translate(${x - R}px, ${y - R}px)`;
        s.magnify(x, y);
      };
      const lay = (fx: number, fy: number) => {
        s.lay(room.clientWidth);
        const { W, H, R } = s.now;
        ring.style.width = ring.style.height = `${R * 2}px`;
        [x, y] = [fx * W, fy * H];
        look();
      };
      lay(0.5, 0.36);
      y = s.onLine(x, y);
      look();
      room.dataset.ready = "";
      let held: { dx: number; dy: number; x: number; y: number; moved: boolean } | null = null;
      ring.onpointerdown = (e) => {
        held = { dx: e.clientX - x, dy: e.clientY - y, x: e.clientX, y: e.clientY, moved: false };
        ring.setPointerCapture(e.pointerId);
      };
      ring.onpointermove = (e) => {
        if (!held) return;
        held.moved ||= Math.hypot(e.clientX - held.x, e.clientY - held.y) > 4;
        if (!held.moved) return;
        [x, y] = [e.clientX - held.dx, e.clientY - held.dy];
        look();
      };
      ring.onpointerup = (e) => {
        if (held && !held.moved) {
          const { R, zoom } = s.now;
          const at = ring.getBoundingClientRect();
          void open(s.at(x + (e.clientX - at.left - R) / zoom, y + (e.clientY - at.top - R) / zoom), false);
        }
        held = null;
      };
      ring.onpointercancel = () => (held = null);
      sheet.current!.onclick = (e) => {
        [x, y] = [e.offsetX, e.offsetY];
        look();
      };
      room.onkeydown = (e) => {
        if (e.altKey || e.ctrlKey || e.metaKey || e.target !== room) return;
        const step = (e.shiftKey ? 6 : 1) * s.now.line;
        const by = { ArrowLeft: [-3 * step, 0], ArrowRight: [3 * step, 0], ArrowUp: [0, -step], ArrowDown: [0, step] }[e.key];
        if (by) {
          e.preventDefault();
          [x, y] = [x + by[0], y + by[1]];
          look();
          const row = s.at(x, y);
          if (row !== null) setUnder((typeof rows[row] === "string" ? "" : "False: ") + titleOf(rows[row]));
        } else if (e.key === "Enter") void open(s.at(x, y), true);
      };
      leave = onWidth(room, () => lay(x / s.now.W, y / s.now.H));
    };
    // Letters come in parts of the alphabet, and only those that are asked for.
    // The fallback is left out: where its file is missing, the whole request would fail at once.
    const fetched = [TEXT, BOLD, LARGE].map((f) => document.fonts.load(f.replace(FAMILY, '"Newsreader Cut"'), "AaÅéő"));
    void Promise.allSettled(fetched).then(() => here && start());
    return () => {
      here = false;
      leave();
    };
  }, [film]);

  return (
    <>
      {film && (
        <div ref={box} className="film" tabIndex={0} role="application" aria-label="All titles of the catalogue in very small print. The arrow keys move the glass, Enter opens the title in its middle.">
          <canvas ref={sheet} />
          <div ref={glass} className="film__glass">
            <canvas ref={lens} />
          </div>
          <p className="film__under" role="status">
            {under}
          </p>
        </div>
      )}
      <Card entry={card?.entry ?? null} keys={card?.keys ?? false} close={() => setCard(null)} />
    </>
  );
}
