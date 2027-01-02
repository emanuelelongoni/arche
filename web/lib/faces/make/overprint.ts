import type { Plate } from "../data";
import chosen from "./overprint.json";
import plates from "./quilt.json";
import { plate } from "./quilt";

/** Figures of the quilt, three to a print. A print that lacks one is left out. */
export function overprint() {
  const box = new Map((plates as [string, string, string][]).map(([reading, figure, b]) => [`${reading}/${figure}`, b]));
  const prints = (chosen as [string, string][][]).map((print) => print.flatMap(([reading, figure]) => plate(reading, figure, box.get(`${reading}/${figure}`)!) ?? []));
  return { overprint: prints.filter((p): p is Plate[] => p.length === 3) };
}
