// What each face shows, made from the library. A new face adds its maker here.
import type { FaceId } from "../faces";
import { struck } from "./claims";
import { descent } from "./descent";
import { film } from "./film";
import { formulas } from "./formulas";
import { quilt } from "./quilt";

/** Each gives {name of the file: what is in it}. What the library no longer has, a maker leaves out. */
export const MAKERS: Record<FaceId, () => Record<string, unknown>> = { film, descent, quilt, formulas, struck };
