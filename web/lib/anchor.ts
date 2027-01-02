// A passage of a page, named so that it is found again when the page is opened elsewhere or its text has changed since.
// Used for the reader's own comments and highlights (study/Marks.tsx) and for what editors say about a text. Nothing
// here is drawn, stored or sent.

export interface Anchor {
  /** "Words" for a chosen passage, otherwise what the part is: "Paragraph", "Figure", "Formula", … */
  kind: string;
  /** The passage, with each formula as its TeX between dollar signs, as in the source of the text. */
  quote: string;
  /** What stands just before and after it. */
  before: string;
  after: string;
  /** The way to the element that holds it, from the nearest one with a name. */
  way: string;
  /** The last heading before it. */
  heading: string | null;
}

const AROUND = 40;
const PARTS = "p, li, h1, h2, h3, h4, figure, table, canvas, svg, form, fieldset, button, a.card, blockquote, dt, dd, summary, textarea, input, label, .katex-display, article, section, aside, header";
const NAMES = [[".drill, .pause, .pile, fieldset, form", "Question"], ["figure, canvas, svg, .aside", "Figure"], ["button, summary", "Button"], [".katex-display", "Formula"], ["table", "Table"], ["h1, h2, h3, h4", "Heading"], ["li", "Point"], ["textarea, input", "Field"], ["p, blockquote, dd, dt", "Paragraph"]];
/** Between two of these a space is read, although none may be typed there. */
const APART = /^(p|li|ul|ol|dl|dt|dd|div|h[1-6]|section|article|aside|header|footer|main|nav|figure|figcaption|table|thead|tbody|tr|td|th|blockquote|details|summary|form|fieldset|legend|button|br|hr)$/;
/** What the reader put on the page, and what is not text. */
const NOT_TEXT = "style, script, noscript, template, .katex-error, [data-study]";
/** A note in the margin stands within the passage it belongs to, but is no part of what that passage says. */
export const ASIDE = ".aside";
const SPACE = /[\s\u200b]/;

const clip = (s: string, most: number) => (s.length > most ? `${s.slice(0, most).trimEnd()}…` : s);

// ── The text of an element, and where each piece of it stands ─────────────────────────────────

/** A piece of text, or a formula, which is always taken whole. */
interface Piece {
  node: Text | Element;
  at: number;
  end: number;
  /** A space stood before it already, so spaces at its beginning were left out. */
  spaced: boolean;
}
export interface Flat {
  text: string;
  pieces: Piece[];
  /** Where the notes in its margin begin, which follow all the rest. */
  notes: number;
}

/** The text of a node with runs of spaces read as one, and for each character of it the place in the node. */
function flatten(raw: string, spaced: boolean): { text: string; from: number[] } {
  let text = "";
  const from: number[] = [];
  for (let i = 0; i < raw.length; i++) {
    const space = SPACE.test(raw[i]);
    if (space && spaced) continue;
    text += space ? " " : raw[i];
    from.push(i);
    spaced = space;
  }
  return { text, from };
}

/** Everything an element says, formulas as they were typed, and the notes in its margin after all the rest. */
export function read(root: Element): Flat {
  let text = "";
  const pieces: Piece[] = [];
  const asides: Element[] = [];
  const spaced = () => !text || text.endsWith(" ");
  const add = (node: Piece["node"], more: string, was: boolean) => {
    if (more) pieces.push({ node, at: text.length, end: (text += more).length, spaced: was });
  };
  const walk = (el: Element) => {
    if (el.classList.contains("katex")) {
      const tex = (el.querySelector("annotation")?.textContent ?? el.textContent ?? "").replace(/\s+/g, " ").trim();
      // The sign after a formula is set inside it, so that no line ends between the two.
      return add(el, `$${tex}$${el.querySelector(".katex-html .stop")?.textContent ?? ""}`, spaced());
    }
    const apart = APART.test(el.localName) || el.classList.contains("katex-display");
    if (apart && !spaced()) text += " ";
    for (let x = el.firstChild; x; x = x.nextSibling) {
      if (x instanceof Text) {
        const was = spaced();
        // Most pieces have no run of spaces, and this is done for whole pages.
        add(x, was || /[\s\u200b]{2}|[^\S ]|\u200b/.test(x.data) ? flatten(x.data, was).text : x.data, was);
      } else if (!(x instanceof Element) || x.matches(NOT_TEXT)) continue;
      else if (x.matches(ASIDE)) asides.push(x);
      else walk(x);
    }
    if (apart && !spaced()) text += " ";
  };
  walk(root);
  const notes = text.length;
  for (const x of asides) {
    if (!spaced()) text += " ";
    walk(x);
  }
  return { text, pieces, notes };
}
/** What a part says itself. A note is a part of its own, since it stands in the paragraph or, on a narrow page, below it. */
const own = ({ text, notes }: Flat) => text.slice(0, notes);
const noteOf = (n: Node) => (n instanceof Element ? n : n.parentElement)?.closest(ASIDE) ?? null;
/** Each note is on the page twice, once for a page with a margin and once for one without, and so is a map of proofs. The style shows one. */
const COPY = ".proofs__in";
export const isHidden = (n: Node) => {
  const copy = (n instanceof Element ? n : n.parentElement)?.closest(`${ASIDE}, ${COPY}`);
  return !!copy && getComputedStyle(copy).display === "none";
};

/** What a passage is looked for in. */
const HOMES = `${PARTS}, ${COPY}`;

/** What an element says, with its formulas as they were typed. */
export const words = (el: Element) => read(el).text.trim();

function rangeIn({ pieces }: Flat, from: number, to: number): Range | null {
  const first = pieces.find((p) => p.end > from);
  const last = pieces.findLast((p) => p.at < to);
  if (!first || !last) return null;
  const range = document.createRange();
  const place = (p: Piece, i: number) => flatten((p.node as Text).data, p.spaced).from[Math.max(0, i - p.at)] ?? 0;
  if (first.node instanceof Text) range.setStart(first.node, place(first, from));
  else range.setStartBefore(first.node);
  if (last.node instanceof Text) range.setEnd(last.node, place(last, to - 1) + 1);
  else range.setEndAfter(last.node);
  return range;
}

// ── Naming a passage ──────────────────────────────────────────────────────────────────────────

/** The part of the page that an element belongs to, the smallest that one would speak of. */
export function part(el: Element): Element | null {
  const small = el.closest(".katex-display, button, summary, canvas, svg, textarea, input, table") ?? el.closest(PARTS);
  if (!small) return null;
  // A drawing or a field is a part of its figure, unless that is most of the page.
  const whole = small.closest("figure, .drill, .pause, .pile, .aside, form, fieldset");
  const fits = whole && whole.getBoundingClientRect().height < innerHeight * 0.9;
  return !small.matches("button, p, li, summary, .katex-display") && fits ? whole : small;
}

function way(el: Element): string {
  const steps: string[] = [];
  for (let x: Element | null = el; x; x = x.parentElement) {
    if (x === document.body || !x.parentElement) {
      steps.unshift(x.localName);
      break;
    }
    // The names that React makes up are others the next time.
    if (x.id && !/^(_r|:r|«r)/.test(x.id)) {
      steps.unshift(`#${CSS.escape(x.id)}`);
      break;
    }
    const { localName } = x;
    steps.unshift(`${localName}:nth-of-type(${[...x.parentElement.children].filter((y) => y.localName === localName).indexOf(x) + 1})`);
  }
  return steps.join(" > ");
}

function headingOf(node: Node): string | null {
  const before = [...document.querySelectorAll("h1, h2, h3")].findLast((h) => h.contains(node) || h.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING);
  return before ? clip(words(before), 120) : null;
}

/** Names the chosen words, or nothing where there are none. A formula that is touched is taken whole. */
export function anchorOf(range: Range): Anchor | null {
  const common = range.commonAncestorContainer;
  const inner = common instanceof Element ? common : common.parentElement;
  const el = inner?.closest(".katex")?.parentElement ?? inner;
  if (range.collapsed || !el || el.closest(NOT_TEXT)) return null;
  // What goes over a note in the margin does not take it along, unless it begins there.
  const begins = noteOf(range.startContainer);
  const home = begins ?? el.closest(HOMES) ?? el;
  const flat = read(home);
  const text = own(flat);
  const touched = flat.pieces.filter((p) => range.intersectsNode(p.node) && noteOf(p.node) === begins);
  let [from, to] = [Infinity, -1];
  for (const p of touched) {
    let [a, b] = [p.at, p.end];
    if (p.node instanceof Text) {
      const { from: places } = flatten(p.node.data, p.spaced);
      const at = (offset: number) => {
        const i = places.findIndex((x) => x >= offset);
        return p.at + (i < 0 ? places.length : i);
      };
      if (p.node === range.startContainer) a = at(range.startOffset);
      if (p.node === range.endContainer) b = at(range.endOffset);
    }
    if (a < b) [from, to] = [Math.min(from, a), Math.max(to, b)];
  }
  while (from < to && text[from] === " ") from++;
  while (to > from && text[to - 1] === " ") to--;
  if (from >= to) return null;
  return {
    kind: "Words",
    quote: text.slice(from, to),
    before: text.slice(Math.max(0, from - AROUND), from),
    after: text.slice(to, to + AROUND),
    way: way(home),
    heading: headingOf(range.startContainer),
  };
}

/** Names a whole part: a figure, a button, a paragraph. */
export function anchorAt(el: Element): Anchor {
  const own = words(el);
  // A scene shows something else at each step of its text, so say which step was on the screen.
  const beside = el.matches("canvas, svg") || !own
    ? [...document.querySelectorAll("main p, article p, section p")].find((p) => {
        const b = p.getBoundingClientRect();
        return b.height && b.top < innerHeight * 0.6 && b.bottom > innerHeight * 0.3;
      })
    : null;
  return {
    kind: NAMES.find(([css]) => el.matches(css))?.[1] ?? "Part",
    quote: clip(own || (beside ? `beside: ${words(beside)}` : ""), 280),
    before: "",
    after: "",
    way: way(el),
    heading: headingOf(el),
  };
}

// ── Finding it again ──────────────────────────────────────────────────────────────────────────

const common = (a: string, b: string) => {
  let n = 0;
  while (n < a.length && n < b.length && a[n] === b[n]) n++;
  return n;
};
const back = (s: string) => [...s].reverse().join("");

type Around = Pick<Anchor, "quote" | "before" | "after">;
/** A few words stand in many places. Unless this much beside them is the same too, they are not the ones that were meant. */
const LONG = 30;
const BESIDE = 12;

/** How much of what stood on one side of a passage is there still: what follows on without a change, or, if a word was changed, the words that stayed when they are most of them. */
function kept(now: string, was: string, before: boolean): number {
  const on = before ? common(back(now), back(was)) : common(now, was);
  const parts = was.split(" ").filter(Boolean);
  const there = new Set(now.split(" "));
  const stayed = [...new Set(parts)].filter((w) => there.has(w));
  return parts.length > 3 && stayed.length * 2 > parts.length ? Math.max(on, stayed.join(" ").length) : on;
}
const sides = ({ before, after }: Around) => [before, after].map((s) => s.trim().length);
/** What `equal` counts where nothing has changed. */
const all = (a: Around) => a.before.length + a.after.length + sides(a).filter((n) => !n).length * BESIDE;

/**
 * Of the places in a part of the page where these very words stand, the one with most of the same around it, and how
 * much that is. To begin or end the part, as they did, counts too. Where there was nothing else in it to speak of, few
 * words must be all of it again.
 */
function equal(text: string, a: Around): { at: [number, number]; alike: number } | null {
  const { quote, before, after } = a;
  if (!quote) return null;
  const [left, right] = sides(a);
  const [first, last] = [text.length - text.trimStart().length, text.trimEnd().length];
  let best: [number, number] | null = null;
  let most = -1;
  for (let i = text.indexOf(quote); i >= 0; i = text.indexOf(quote, i + 1)) {
    const to = i + quote.length;
    const beside = kept(text.slice(Math.max(0, i - AROUND), i), before, true) + kept(text.slice(to, to + AROUND), after, false);
    const [begins, ends] = [!left && i <= first, !right && to >= last];
    if (quote.length < LONG && (left + right < BESIDE ? beside < left + right || !((left || begins) && (right || ends)) : beside < BESIDE)) continue;
    const alike = beside + (begins ? BESIDE : 0) + (ends ? BESIDE : 0);
    if (alike > most) [most, best] = [alike, [i, to]];
  }
  return best && { at: best, alike: most };
}
/** If the words themselves were changed: what now stands between their neighbours. */
function changed(text: string, { quote, before, after }: Around): [number, number] | null {
  if (!quote || before.length < BESIDE || after.length < BESIDE) return null;
  const i = text.indexOf(before);
  if (i < 0 || text.indexOf(before, i + 1) >= 0) return null;
  const from = i + before.length;
  const to = text.indexOf(after, from);
  const now = to - from;
  return now > 0 && now < quote.length * 2 + 20 && now > quote.length / 2 - 20 && text.slice(from, to).trim() ? [from, to] : null;
}
/** Where the passage stands now in the text of one part, such as a paragraph. Of several equal ones the one with the same neighbours; if its own words were changed, what now stands between those neighbours; null rather than a guess. */
export const locate = (text: string, a: Around): [number, number] | null => equal(text, a)?.at ?? changed(text, a);

/** The parts of the page that hold these words, each the smallest. */
function* partsWith(quote: string, root: Element, flat: (el: Element) => Flat): Generator<Element> {
  if (!quote) return;
  const { text, pieces } = flat(root);
  const parts = new Set<Element>();
  let n = 0;
  for (let i = text.indexOf(quote); i >= 0; i = text.indexOf(quote, i + 1)) {
    while (n < pieces.length - 1 && pieces[n].end <= i) n++;
    const { node } = pieces[n];
    const note = noteOf(node);
    let x: Element | null = note ?? (node instanceof Element ? node : node.parentElement)?.closest(HOMES) ?? null;
    while (!note && x && x !== root && root.contains(x) && !own(flat(x)).includes(quote)) x = x.parentElement?.closest(HOMES) ?? null;
    if (!x || !root.contains(x)) x = root;
    if (parts.has(x)) continue;
    parts.add(x);
    if (!isHidden(x)) yield x;
  }
}

/**
 * The passage or part on the page as it is now, or null. To find several, give the same `known` each time, so that the
 * page is read only once, and a new one after the page has changed.
 */
export function find(anchor: Anchor, root: Element = document.body, known: Map<Element, Flat> = new Map()): Range | Element | null {
  const flat = (el: Element) => known.get(el) ?? (known.set(el, read(el)), known.get(el)!);
  let el: Element | null = null;
  try {
    el = anchor.way ? document.querySelector(anchor.way) : null;
  } catch {
    // Not a way that this browser can read.
  }
  if (el && !root.contains(el)) el = null;
  if (anchor.kind === "Words") {
    // Nothing stands everywhere, and the search for it would not end.
    if (!anchor.quote) return null;
    // The place it had is only where to look first: a paragraph put in above moves every place below it. The other parts
    // of the page are looked at if anything around the words is different there.
    const home = el && el !== root && !isHidden(el) ? el : null;
    const near = home && equal(own(flat(home)), anchor);
    const full = all(anchor);
    if (near && near.alike >= full) return rangeIn(flat(home), ...near.at);
    // A heading is a heading still, and not the line about it in the contents.
    const kind = el?.localName ?? anchor.way.match(/([a-z0-9]+):nth[^>]*$/)?.[1];
    const isKind = (x: Element) => (kind ? x.localName === kind : anchor.heading === anchor.quote && /^h\d$/.test(x.localName));
    const alone = anchor.quote.length < LONG && sides(anchor)[0] + sides(anchor)[1] < BESIDE;
    let [best, most] = [near && { home: home!, at: near.at }, near ? near.alike + 1 : -1];
    for (const x of partsWith(anchor.quote, root, flat)) {
      if (x === home || (alone && !isKind(x))) continue;
      const got = equal(own(flat(x)), anchor);
      const alike = got ? got.alike + (isKind(x) ? 1 : 0) : -1;
      if (got && alike > most) [best, most] = [{ home: x, at: got.at }, alike];
      if (alike > full) break;
    }
    if (best) return rangeIn(flat(best.home), ...best.at);
    for (const part of home ? [home, root] : [root]) {
      const at = changed(own(flat(part)), anchor);
      if (at) return rangeIn(flat(part), ...at);
    }
    return null;
  }
  const beside = anchor.quote.startsWith("beside: ");
  const start = anchor.quote.replace(/^beside: /, "").replace(/…$/, "").slice(0, 60);
  if (el && (!start || beside || flat(el).text.includes(start))) return el;
  return (start && [...root.querySelectorAll("p, li, h1, h2, h3, figure, button, table")].find((x) => flat(x).text.includes(start))) || el;
}
