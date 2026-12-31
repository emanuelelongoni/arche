import { kept } from "../kit";
import { LAST, spiral, twelve, type Vec } from "./sphere";

/** The reader's twelve, as far as they have been moved from the pile (0 to 100), and the reader's thirteen. */
export const own = kept<{ far: number; thirteen: Vec[] }>({ far: 0, thirteen: spiral(13) });
export const moved = (far: number) => twelve(1 + (far / 100) * (LAST - 1));
