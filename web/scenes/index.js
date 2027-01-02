import { run } from "./engine.js";

/** One file for each treatise, subject, arc and turn of the atlas, fetched only when its page is opened. */
const SCENES = {
  loops: () => import("./loops.js"),
  topology: () => import("./topology.js"),
  table: () => import("./table.js"),
  waves: () => import("./waves.js"),
  primes: () => import("./primes.js"),
  film: () => import("./film.js"),
  planes: () => import("./planes.js"),
  bells: () => import("./bells.js"),
  roots: () => import("./roots.js"),
  squares: () => import("./squares.js"),
  reversed: () => import("./reversed.js"),
  horizon: () => import("./horizon.js"),
  lens: () => import("./lens.js"),
  game: () => import("./game.js"),
  grids: () => import("./grids.js"),
  halves: () => import("./halves.js"),
  zero: () => import("./zero.js"),
  sign: () => import("./sign.js"),
  groups: () => import("./groups.js"),
  linear: () => import("./linear.js"),
  best: () => import("./best.js"),
  lists: () => import("./lists.js"),
};

export const start = async (name, el) => run((await SCENES[name]()).default, el);
