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

// Keep direct addresses and numbered bookmarks stable while a subject
// is withdrawn from the public indexes.
export const listed = (key: string) => key !== "chem";
