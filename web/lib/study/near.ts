// The part of a path that stands on the front page.
import type { Station } from "./path";

/** What stands on the front page of a path: the last station behind, where one is, the next two, and the goal. */
export function near(stations: Station[]): { shown: Station[]; between: number } {
  const at = stations.findIndex((x) => x.state !== "behind");
  if (at < 0) return { shown: stations.slice(-3), between: 0 };
  const first = stations.slice(Math.max(0, at - 1), at + 3);
  const rest = stations.slice(at + 3);
  // A line that stands for one station takes as much room as the station.
  if (rest.length <= 2) return { shown: [...first, ...rest], between: 0 };
  return { shown: [...first, rest.at(-1)!], between: rest.length - 1 };
}
