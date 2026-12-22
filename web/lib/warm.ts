// What the first page would otherwise wait for: which atoms point at which, the developments, the chapters and the maps.
import { developments, shownIn } from "./developments";
import { shelves } from "./chapters";
import { inquiries } from "./inquiries";
import { incoming } from "./repo";

export function warm() {
  incoming("");
  for (const d of developments().values()) for (const id of d.shows) shownIn(id);
  shelves();
  inquiries();
}
