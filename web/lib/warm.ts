// What the first page would otherwise wait for: which atoms point at which, and the developments.
import { developments, shownIn } from "./developments";
import { incoming } from "./repo";

export function warm() {
  incoming("");
  for (const d of developments().values()) for (const id of d.shows) shownIn(id);
}
