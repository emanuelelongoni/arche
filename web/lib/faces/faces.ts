// Reference, the catalogue, has another face each day under the page of the day: components/faces. Chosen in advance, like the days.
import { plus, short } from "../days/days";

export type FaceId = "film" | "descent" | "quilt" | "formulas" | "struck" | "numbers" | "overprint" | "line" | "spiral" | "stripes" | "hinge" | "signs";

export interface Face {
  id: FaceId;
  /** What one sees, for whoever plans the next one: neighbouring days should differ in all of it. */
  look: string;
}
export const FACES: Record<FaceId, Face> = {
  film: { id: "film", look: "White on ultramarine. The titles of the catalogue in tiny print, and a glass to read it with." },
  descent: { id: "descent", look: "Strata from pale sky to black earth. One theorem at the top, and what it rests on down to the ground." },
  quilt: { id: "quilt", look: "Squares in nine strong colours. Figures of the readings without their words." },
  formulas: { id: "formulas", look: "Black on yellow. Nothing but formulas, each row as wide as the sheet." },
  struck: { id: "struck", look: "Black and red on white, in very large letters. Sentences that sound right, struck out as one reads on." },
  numbers: { id: "numbers", look: "Lilac on dark green. One numeral as large as the sheet, counted upwards by hand, and the titles that speak of it." },
  overprint: { id: "overprint", look: "Three inks on white paper, pink, yellow and blue. Three figures printed over each other, to be pulled apart." },
  line: { id: "line", look: "White and orange on black. A whole proof in one line of letters as high as the screen, read sideways." },
  spiral: { id: "spiral", look: "Crimson on pink. All questions of the catalogue in one spiral that winds inwards without end." },
  stripes: { id: "stripes", look: "Upright stripes in nine soft colours, a row for each subject. Each stripe is a family, as wide as it has entries." },
  hinge: { id: "hinge", look: "Black typewriter letters on vermilion. Titles that share one word, which stands on a strip of white, and turn to another when it is pressed." },
  signs: { id: "signs", look: "Aubergine on mint. Signs of mathematics, each stretched to fill a box of a printer's case, roughly the larger the more entries use it; one that is pressed swells, and the others make room." },
};

/** The first day that has a face. At a release it is set to the day of the release, as long as no reader has seen one. */
export const FIRST_FACE = "2026-12-31";
/** One for each day, in advance. A day that is over is never changed; new faces go to the end. */
export const FACE_PLAN: FaceId[] = ["film", "descent", "quilt", "formulas", "struck", "numbers", "overprint", "line", "spiral", "stripes", "hinge", "signs"];

/** The face of a day. After the last one that was planned they come round again, and so they do before the first. */
export function faceOn(date: string): Face {
  const n = Math.round((Date.parse(date) - Date.parse(FIRST_FACE)) / 86_400_000);
  return FACES[FACE_PLAN[((n % FACE_PLAN.length) + FACE_PLAN.length) % FACE_PLAN.length]];
}
/** Until when there is a new one each day, in words, for whoever makes the next. */
export const plannedUntil = () => short(plus(FIRST_FACE, FACE_PLAN.length - 1));
