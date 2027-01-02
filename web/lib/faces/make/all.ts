// What each face shows, made from the library. A new face adds its maker here.
import type { FaceId } from "../faces";
import { struck } from "./claims";
import { descent } from "./descent";
import { film } from "./film";
import { formulas } from "./formulas";
import { hinge } from "./hinge";
import { line } from "./line";
import { numbers } from "./numbers";
import { overprint } from "./overprint";
import { quilt } from "./quilt";
import { signs } from "./signs";
import { spiral } from "./spiral";
import { stripes } from "./stripes";

/** Each gives {name of the file: what is in it}. What the library no longer has, a maker leaves out. */
export const MAKERS: Record<FaceId, () => Record<string, unknown>> = { film, descent, quilt, formulas, struck, numbers, overprint, line, spiral, stripes, hinge, signs };
