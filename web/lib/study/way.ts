// The way to something a reader wants to reach: which readings, and in what order. It does not depend on what the
// reader has, so it stays the same while they walk it. What is made of it for one reader is in path.ts.
import type { NextData, Placing } from "./next";

/**
 * How one goes. `straight` is only what the aim needs. `views` adds the readings beside the way, as soon as they can
 * be followed. `ground` takes every inquiry on the way whole, and passes over a reading only if one has it firmly.
 */
export type Way = "straight" | "views" | "ground";
export const WAYS: Way[] = ["straight", "views", "ground"];
/** From here on a reading counts as had without having been read, on each way. */
export const HAVE: Record<Way, number> = { straight: 0.8, views: 0.8, ground: 0.85 };
/** The same after it was read. Without this the way would lead back to one page again and again. */
export const READ = 0.4;
export const wayOf = (x: string | null | undefined): Way => WAYS.find((w) => w === x) ?? "straight";

/** What the reader is to see on the way: a station that somebody wrote, or an inquiry. */
export interface Stop {
  read: number[];
  title?: string;
  why?: string;
}
/** Readings of one inquiry in a row, or a station that somebody wrote. */
export interface Leg extends Stop {
  inquiry: string;
}

/** One entry of the library on the last stretch, which no reading shows. */
export interface Entry {
  id: string;
  href: string;
  /** Statement, definition and so on. */
  kind: string;
  /** Its name, as HTML and as text. */
  title: string;
  plain: string;
  minutes: number;
  /** The readings it stands on, by their places. */
  on: number[];
  /** Entries before it, by their places in the same list, and what it takes from each, as HTML. */
  needs: { to: number; why: string }[];
  /** Nobody has written down all it needs, so something may be missing before it. */
  open?: true;
}
/** The end of the way to an entry: `/next/to/<entry>` gives it. */
export interface Ending {
  /** The entry, or the statement to which a proof belongs. */
  id: string;
  title: string;
  plain: string;
  /** The readings that lead there; if one shows the entry, that one. */
  on: number[];
  /** What is left behind them, in an order in which it can be read, the entry last. Empty if a reading shows it. */
  last: Entry[];
}
/** The end of the way, if the aim is an entry and it was fetched. */
export const endingTo = (d: Pick<NextData, "endings">, goal: string | null): Ending | null => (goal?.startsWith("atom:") && d.endings?.[goal.slice(5)]) || null;

/** The readings that some readings stand on, themselves included. */
export function below(d: Pick<Placing, "readings">, from: number[]): Set<number> {
  const way = new Set<number>();
  const add = (i: number) => {
    if (way.has(i)) return;
    way.add(i);
    d.readings[i].needs.forEach(add);
  };
  from.forEach(add);
  return way;
}

/** The aim of whoever wants to study all there is. It has no way of its own; stretch.ts takes some weeks of it at a time. */
export const EVERYTHING = "all";
export const inquiry = (d: Pick<NextData, "readings">, id: string) => {
  const own = d.readings.flatMap((r, i) => (r.inquiry === id ? [i] : []));
  const spine = own.filter((i) => d.readings[i].role === "spine");
  return spine.length ? spine : own;
};
/**
 * What an aim asks for, in order; nothing, if there is no such aim. An aim is the name of an inquiry, or `idea:` with
 * a path of library/paths, `subject:` with a subject, `read:` with a reading, `atom:` with an entry of the library, or `page:` with the address of a larger text.
 * For an entry these are the readings that lead to it. There may be none, although there is such an aim.
 */
export function stops(d: NextData, goal: string | null): Stop[] {
  if (!goal) return [];
  const [kind, id] = goal.includes(":") ? [goal.slice(0, goal.indexOf(":")), goal.slice(goal.indexOf(":") + 1)] : ["", goal];
  if (kind === "idea") return d.ideas.find((x) => x.id === id)?.stations ?? [];
  if (kind === "atom") {
    const on = endingTo(d, goal)?.on ?? [];
    return on.length ? [{ read: on }] : [];
  }
  if (kind === "page") {
    // A larger text chosen at /way: what it gathers and what it needs.
    const w = d.works?.find((w) => id === w.href || id.startsWith(`${w.href}/`));
    const read = [...new Set([...(w?.of.flat() ?? []), ...(w?.needs ?? []).map((n) => n.of)])];
    return read.length ? [{ read }] : [];
  }
  if (kind === "read") return d.readings.flatMap((r, i) => (r.id === id ? [{ read: [i] }] : []));
  if (kind === "subject") {
    const tree = d.subjects.findIndex((t) => t.id === id);
    return [...new Set(d.readings.filter((r) => r.tree === tree).map((r) => r.inquiry))].map((q) => ({ read: inquiry(d, q) }));
  }
  const read = inquiry(d, id);
  // First what its long text needs, so that one can begin with it as early as possible.
  const first = (d.works?.find((w) => w.id === `inquiry:${id}`)?.needs ?? []).flatMap((n) => (n.light ? [] : [n.of]));
  return read.length ? [...(first.length ? [{ read: first }] : []), { read }] : [];
}

/** The readings on the way to an aim, themselves included. */
export const wayTo = (d: NextData, goal: string | null): Set<number> => below(d, stops(d, goal).flatMap((s) => s.read));

/**
 * The whole way. Each reading comes after those it needs, and as many as possible of one inquiry come in a row, so
 * that one does not have to change the matter more often than necessary.
 */
export function legs(d: NextData, goal: string | null, way: Way): Leg[] {
  const all = stops(d, goal);
  const done = new Set<number>();
  const out: Leg[] = [];
  const put = (i: number) => {
    done.add(i);
    const last = out.at(-1);
    if (last && !last.title && last.inquiry === d.readings[i].inquiry) last.read.push(i);
    else out.push({ inquiry: d.readings[i].inquiry, read: [i] });
  };
  const free = (i: number) => !done.has(i) && d.readings[i].needs.every((j) => done.has(j));
  // Beside the way, and nothing new is needed for it.
  const beside = () => {
    if (way === "views") d.readings.forEach((r, i) => r.role !== "spine" && out.at(-1)?.inquiry === r.inquiry && !out.at(-1)!.title && free(i) && put(i));
  };
  for (const s of all) {
    let want = below(d, s.read);
    if (way === "ground") want = below(d, [...new Set([...want].map((i) => d.readings[i].inquiry))].flatMap((q) => inquiry(d, q)).concat(s.read));
    // A station is kept together at the end, with everything it needs before it.
    const own = new Set(s.title ? s.read : []);
    const aim = new Set(s.read.map((i) => d.readings[i].inquiry));
    const before = [...want].filter((i) => !own.has(i) && !done.has(i));
    // What needs a reading of the station and is needed by another one of it belongs to the station.
    const amid = before.filter((i) => [...below(d, [i])].some((j) => own.has(j) && !done.has(j)));
    const run = (left: Set<number>) => {
      while (left.size) {
        // How many of each inquiry could be read in a row from here.
        const rows = new Map<string, number[]>();
        for (const q of new Set([...left].map((i) => d.readings[i].inquiry))) {
          const row: number[] = [];
          const has = new Set(done);
          for (let more = true; more; ) {
            more = false;
            for (const i of [...left].sort((a, b) => a - b))
              if (d.readings[i].inquiry === q && !has.has(i) && d.readings[i].needs.every((j) => has.has(j))) (has.add(i), row.push(i), (more = true));
          }
          if (row.length) rows.set(q, row);
        }
        // Rather an inquiry that is then finished, and the one that was asked for last.
        const worth = ([q, row]: [string, number[]]) => row.length + ([...left].filter((i) => d.readings[i].inquiry === q).length === row.length ? 10 : 0) - (aim.has(q) ? 100 : 0);
        const best = [...rows].sort((x, y) => worth(y) - worth(x) || x[1][0] - y[1][0])[0];
        best[1].forEach((i) => (put(i), left.delete(i)));
        beside();
      }
    };
    run(new Set(before.filter((i) => !amid.includes(i))));
    if (s.title) {
      // Those met before stay in the station, since it is about them. A reading has a later place than all it needs.
      const read = [...s.read, ...amid].sort((x, y) => x - y);
      read.forEach((i) => done.add(i));
      out.push({ inquiry: d.readings[s.read[0]].inquiry, ...s, read });
    }
  }
  return out;
}
