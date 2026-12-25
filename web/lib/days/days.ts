// The page of the day: what is shown on which day. Chosen in advance, one line for each day.
// A post is a small thing to do, with a look of its own, that opens a reading. The rules are in web/DESIGN.md, "The page of the day".

/** Posts are sorted by what the reader does, not by subject: a subject shows in the look and in where the post leads. */
export const FAMILIES = {
  whole: "One idea, everywhere",
  move: "Something to move",
  play: "A game",
  look: "A proof to look at",
  wager: "A wager",
  trick: "A trick, and how it is done",
  build: "Something to build",
  riddle: "A riddle",
  world: "Something from the world",
} as const;
export type Family = keyof typeof FAMILIES;

export interface Way {
  /** What kind of step it is from here. */
  step: string;
  href: string;
  title: string;
  why: string;
  /** A figure of that reading, which becomes the picture of its card: node scripts/day-art.mjs */
  art: string;
}
export interface Post {
  id: PostId;
  family: Family;
  title: string;
  /** What to do with it, in a line or two. */
  say: string;
  read: { href: string; text: string };
  ways: [Way, Way, Way];
  /** The real things that its look comes from. */
  look: string;
  /** The grounds of the three cards, the colour of their lines, and the one that shines. */
  cards: { grounds: [string, string, string]; line: string; spark: string };
}
export type PostId = "whole" | "isle" | "lamps" | "seventh" | "wager" | "pair" | "solid" | "midnight" | "names";

const way = (step: string, id: string, art: string, title: string, why: string): Way => ({ step, href: `/read/${id}`, art, title, why });
const ON = "One step further";
const UNDER = "What it stands on";
const ALIKE = "Alike, somewhere else";

export const POSTS: Record<PostId, Post> = {
  whole: {
    id: "whole",
    family: "whole",
    title: "Every step goes up. After sixteen steps you are back where you began.",
    say: "Follow one of the walkers. Then walk round the tower and see what became of them.",
    read: { href: "#story", text: "Read the story" },
    ways: [
      way(ON, "dev.lin.systems.obstruction.no-solution", "triangle", "What prevents a system from being solvable?", "Six harmless equations, and no solution. Is there always a reason that one can show? Here the answer is yes."),
      way(UNDER, "dev.top.built.patching.cut-and-join", "zigzag", "What does a part of a space inherit?", "Cut a function into pieces, and each piece is fine. Some cuts hide nothing. Others hide everything."),
      way(ALIKE, "dev.nt.digits.expansion.digits-to-the-left", "tree", "What happens if the digits go on to the left?", "What a number leaves after division by 10, by 100, by 1000 and so on: here all these answers are put together."),
    ],
    look: "The red and rose walls of La Muralla Roja, which Ricardo Bofill built above the sea at Calp in Spain, and the towers of Escher.",
    cards: { grounds: ["#a8324f", "#17394f", "#d9573f"], line: "#ffe9d2", spark: "#ffc861" },
  },
  isle: {
    id: "isle",
    family: "move",
    title: "A map of the island lies on the island. One point is exactly over itself.",
    say: "Drag the small map wherever you like. There is always such a point, and never a second one.",
    read: { href: "/read/dev.ana.contract.banach.repeating-a-step", text: "Read why" },
    ways: [
      way(ON, "dev.ana.contract.picard.one-future", "cone", "When does a law of change fix the future?", "The same step, repeated on whole films instead of points."),
      way(UNDER, "dev.ana.near.nested.nowhere-to-meet", "tails", "What if points come closer and closer, and there is nothing where they should meet?", "The maps in the map shrink towards a point. That there is one has to be said of the space."),
      way(ALIKE, "dev.set.numbers.recursion.postman", "follow", "What are the natural numbers, if all we know is what comes next?", "One step, again and again, before there are any distances."),
    ],
    look: "A survey sheet: contour lines, layered tints for the height, a pale sea.",
    cards: { grounds: ["#547748", "#1f4a4d", "#8a5a3c"], line: "#eef1de", spark: "#ffd27a" },
  },
  lamps: {
    id: "lamps",
    family: "play",
    title: "Every window switches its neighbours too. Can you light the whole house?",
    say: "Press a window. Its light changes, and so do the lights above, below and beside it.",
    read: { href: "/read/dev.lin.dual.transpose.all-lamps-on", text: "Read why it always works" },
    ways: [
      way(ON, "dev.lin.dual.second.baskets-and-prices", "square", "Why does only the second dual come for free?", "The proof looks at the lamps through measurements. Here the measurements are measured."),
      way(UNDER, "dev.lin.systems.obstruction.no-solution", "landings", "What prevents a system from being solvable?", "Nobody has to find a plan if one can show that nothing stands in its way."),
      way(ALIKE, "dev.comb.graphs.eulerian.every-line-once", "bridges", "When can one walk along every line exactly once?", "There, too, only odd and even count."),
    ],
    look: "The front of a house at night, seen from across the street.",
    cards: { grounds: ["#35375a", "#151b33", "#6b4f63"], line: "#f6ecd6", spark: "#ffc861" },
  },
  seventh: {
    id: "seventh",
    family: "look",
    title: "The black triangle is one seventh of the large one, whatever you do to it.",
    say: "Each line goes from a corner to a point one third along the opposite side. Pull the corners about.",
    read: { href: "/read/dev.geo.affine.ceva.masses-and-water", text: "Read what the seven is" },
    ways: [
      way(ON, "dev.geo.affine.determined.three-points", "nicest", "How much of a map must one know to know all of it?", "Three corners decide where everything else goes. So the seventh stays."),
      way(UNDER, "dev.geo.affine.thales.without-a-ruler", "shadows", "What can be measured without a ruler?", "A third of the way is a third of the way, in every picture of the triangle."),
      way(ALIKE, "dev.grp.actions.torsor.points-without-origin", "medians", "What can one do with points when none of them is zero?", "The reading puts masses in the corners. Here is why that needs no zero."),
    ],
    look: "Oliver Byrne’s Euclid of 1847, where red, blue and yellow stand in the place of letters.",
    cards: { grounds: ["#0f628f", "#111111", "#c9271f"], line: "#fffbf0", spark: "#fbc42d" },
  },
  wager: {
    id: "wager",
    family: "wager",
    title: "You and your friend get the same payments, in another order. Do you end up with the same?",
    say: "Each of you is given 1, ⅓, ⅕, … and gives back ½, ¼, ⅙, … Nothing is left out and nothing comes twice.",
    read: { href: "/read/dev.ana.series.rearrangement.the-head-start", text: "Read where the money comes from" },
    ways: [
      way(ON, "dev.ana.exchange.double-sum.coins-and-debts", "takagi", "May one add infinitely many numbers in any order?", "An inheritance that is worth nothing by rows, and one coin by columns."),
      way(UNDER, "dev.ana.series.blocks.over-the-edge", "pile", "How can one see whether an infinite sum has a value?", "Books pushed over the edge of a table reach as far as one likes."),
      way(ALIKE, "dev.comb.tally.double-count.two-ways", "corner", "What does one learn by counting the same thing twice?", "In a finite table the order never matters, and that alone proves a good deal."),
    ],
    look: "A page of an account book, in the two inks of a bookkeeper.",
    cards: { grounds: ["#24476b", "#7a2430", "#3d4a3a"], line: "#f4ead2", spark: "#ffb74d" },
  },
  pair: {
    id: "pair",
    family: "trick",
    title: "Think of two numbers. Tell me only one, and I shall name both.",
    say: "Take whole numbers, zero is allowed. Do this in your head, or on paper.",
    read: { href: "/read/dev.cat.pairing.cantor.one-number-two-answers", text: "Read what one can hide in a number" },
    ways: [
      way(ON, "dev.cat.families.regroup.brackets", "wires", "How does one calculate with products that nobody has built?", "Two in one is a pair. With three, somebody has to say where the brackets go."),
      way(UNDER, "dev.comb.tally.rules.same-number", "exchange", "When have two collections the same number of elements?", "As many pairs as numbers: here is what that means."),
      way(ALIKE, "dev.ring.crt.pair.which-remainders-occur", "grid", "Which pairs of remainders occur?", "Another number that holds two."),
    ],
    look: "A conjuror’s bill from the time of gaslight.",
    cards: { grounds: ["#7a1c2b", "#2b0f18", "#8c5a1e"], line: "#f3e4c6", spark: "#ffcf6b" },
  },
  solid: {
    id: "solid",
    family: "build",
    title: "Three pentagons leave a gap of 36 degrees. The gap knows how large the solid will be.",
    say: "Fold the cardboard until it closes, and turn it about. At every corner three pentagons meet.",
    read: { href: "/read/dev.geo.motions.solids.three-pentagons", text: "Read how it knows" },
    ways: [
      way(ON, "dev.grp.actions.orbit-counting.colourings", "cycles", "How many necklaces, bracelets and coloured cubes are there?", "Take a finished solid in your hand and turn it. Which colourings look the same?"),
      way(UNDER, "dev.geo.motions.isometry.seven-trees", "plan", "Which maps keep distances?", "What one may do with cardboard without bending or stretching it."),
      way(ALIKE, "dev.geo.motions.centre.impossible-brooch", "wish", "Which groups can a figure in the plane have?", "A jeweller declines an order, because no brooch can be like that."),
    ],
    look: "A cutting mat, brown card and white tape.",
    cards: { grounds: ["#1f5f59", "#6d4f2f", "#123c42"], line: "#f4ead8", spark: "#f0b45c" },
  },
  midnight: {
    id: "midnight",
    family: "riddle",
    title: "At midnight, will the lamp be on or off?",
    say: "It was switched on when the day began. It is switched whenever half of the time left until midnight is over.",
    read: { href: "/read/dev.ana.series.abel.fading-weights", text: "Read what one can still say" },
    ways: [
      way(ON, "dev.ana.tauberian.methods.doubling-for-ever", "reach", "How far can a divergent series be summed?", "What is 1 + 2 + 4 + 8 and so on? A computer has an answer."),
      way(UNDER, "dev.ana.series.rearrangement.the-head-start", "table", "May the terms of an infinite sum be moved?", "A sum without end is a limit, and it remembers the order."),
      way(ALIKE, "dev.set.numbers.reals.three-dots", "zoom", "What is missing between the fractions, and how is it added?", "Is 0.999… equal to 1? That is about endlessly many steps as well."),
    ],
    look: "One bulb in a dark room.",
    cards: { grounds: ["#3a2a12", "#120d08", "#5c3a14"], line: "#f1dfb8", spark: "#ffd873" },
  },
  names: {
    id: "names",
    family: "world",
    title: "Nobody agrees what today is called. Everybody agrees how long ago your birthday was.",
    say: "Choose a day, then change the calendar. All names change. The number between the two days does not.",
    read: { href: "/read/dev.grp.actions.torsor.points-without-origin", text: "Read about points without a zero" },
    ways: [
      way(ON, "dev.grp.actions.torsors.fibre-of-multiplication", "line", "What is left of a group if we keep only how it moves itself?", "The steps from day to day are a group. The days are what they move."),
      way(UNDER, "dev.set.numbers.pairs.minus-times-minus", "lines", "What is a negative number, and what is a fraction?", "Differences come first. The numbers are made out of them."),
      way(ALIKE, "dev.fld.symmetry.torsor.as-many-as-the-degree", "doubling", "When are there as many symmetries as the degree?", "The same thing among the roots of an equation: none of them is the first."),
    ],
    look: "A tear-off calendar, in black and red.",
    cards: { grounds: ["#b01c1f", "#1c1a1a", "#5f7a7c"], line: "#fffdf6", spark: "#ffd166" },
  },
};

/** The days and their posts, in order and without a gap. Add new days at the end; a day that is over is never changed. */
export const FIRST = "2026-12-25";
export const PLAN: PostId[] = ["whole", "isle", "lamps", "seventh", "wager", "pair", "solid", "midnight", "names"];

const DAY = 86_400_000;
const isDate = (s: string) => /^\d{4}-\d\d-\d\d$/.test(s) && !Number.isNaN(Date.parse(s)) && new Date(s).toISOString().startsWith(s);
const nth = (date: string) => Math.round((Date.parse(date) - Date.parse(FIRST)) / DAY);
export const plus = (date: string, days: number) => new Date(Date.parse(date) + days * DAY).toISOString().slice(0, 10);

export interface Shown {
  date: string;
  post: Post;
  /** The day it was first shown, if that was another one. */
  first: string | null;
}
/** What a day shows. After the last day that was planned the posts come round again, and say so. */
export function shownOn(date: string): Shown | null {
  const n = isDate(date) ? nth(date) : -1;
  if (n < 0) return null;
  const i = n < PLAN.length ? n : (n - PLAN.length) % PLAN.length;
  return { date, post: POSTS[PLAN[i]], first: i === n ? null : plus(FIRST, i) };
}

/** The date at a moment, in a time zone; without one, where this runs. */
export function dateAt(at: number, timeZone?: string): string {
  try {
    const p = Object.fromEntries(new Intl.DateTimeFormat("en-US", { timeZone, year: "numeric", month: "2-digit", day: "2-digit" }).formatToParts(at).map((x) => [x.type, x.value]));
    return `${p.year}-${p.month}-${p.day}`;
  } catch {
    // An unknown time zone.
    return new Date(at).toISOString().slice(0, 10);
  }
}
/** The latest date that anybody on earth has by now. A day after it is not shown to anyone. */
export const latest = (now: number) => dateAt(now, "Pacific/Kiritimati");

export const inWords = (date: string, year = false) => new Date(date).toLocaleDateString("en-GB", { timeZone: "UTC", weekday: "long", day: "numeric", month: "long", ...(year ? { year: "numeric" } : {}) }).replace(",", "");
export const short = (date: string) => new Date(date).toLocaleDateString("en-GB", { timeZone: "UTC", day: "numeric", month: "long" });
