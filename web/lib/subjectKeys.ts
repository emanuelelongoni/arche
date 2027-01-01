/** The catalogue uses the short keys of the atom families. A course can
 * gather several families under a single subject in the study plan. */
export const courseFor = new Map([
  ["grp", "groups"],
  ["ring", "rings"],
  ["mod", "rings"],
  ["fld", "fields"],
  ["lin", "linear"],
  ["nt", "numbers"],
  ["comb", "combinatorics"],
  ["ana", "analysis"],
  ["prob", "probability"],
  ["geo", "geometry"],
  ["top", "topology"],
  ["phys", "physics"],
  ["alg", "algebra"],
  ["cat", "categories"],
  ["logic", "logic"],
  ["set", "logic"],
]);

// The site is about mathematics for now (the owner, 31 December 2026). What belongs to another subject stays in the
// repository and is not on the site: not in a list, not under its address, not in the search and not for assistants.
// Whatever reads the library asks here (repo.ts, developments.ts, drills.ts, plan.ts and others), so this is the only place to change.
const AWAY = ["chem", "phys"];
/** Families of a subject that is shown, which belong to another one: these are philosophy. */
const FAMILIES = ["logic-descriptions"];
const TREES = ["physics"];
const GROUNDS = ["physics", "philosophy"];

/** Whether a subject of the catalogue is on the site, by its short key. */
export const listed = (key: string) => !AWAY.includes(key);
/** Whether an atom, a problem, a reading or a family is, by its name. */
export const onSite = (id: string) => {
  const name = id.replace(/^(?:x|dev)\./, "").replace(".", "-");
  return listed(name.split("-")[0]) && !FAMILIES.some((f) => name === f || name.startsWith(`${f}.`));
};
/** Whether a tree of the plan is. */
export const treeOnSite = (id: string) => !TREES.includes(id);
/** Whether the paths of ideas ask about it, as something that a reader knows from elsewhere. */
export const groundOnSite = (id: string) => !GROUNDS.includes(id);
