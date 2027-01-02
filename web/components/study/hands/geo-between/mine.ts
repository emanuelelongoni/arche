import { kept } from "../kit";
import type { Light } from "./lights";

/** The reader's light D, and how the three lamps stand: kept from one plate to the next. */
export const mine = kept<{ d: Light; n: number[]; left: boolean[]; seen: string[] }>({ d: [1, 5, 4], n: [1, 1, 1], left: [false, false, false], seen: [] });
