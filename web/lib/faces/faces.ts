// Reference, the catalogue, has another face each day under the page of the day: components/faces. Chosen in advance, like the days.
import { plus, short } from "../days/days";

export type FaceId = "film" | "descent" | "quilt" | "formulas" | "struck";

export interface Face {
  id: FaceId;
  /** What one sees, for whoever plans the next one: neighbouring days should differ in all of it. */
  look: string;
}
export const FACES: Record<FaceId, Face> = {
  film: { id: "film", look: "White on ultramarine. Every title of the catalogue in tiny print, and a glass to read it with." },
  descent: { id: "descent", look: "Strata from pale sky to black earth. One theorem at the top, and what it rests on down to the ground." },
  quilt: { id: "quilt", look: "Squares in nine strong colours. Figures of the readings without their words." },
  formulas: { id: "formulas", look: "Black on yellow. Nothing but formulas, each row as wide as the sheet." },
  struck: { id: "struck", look: "Black and red on white, in very large letters. Sentences that sound right, struck out as one reads on." },
};

/** The first day that has a face. At a release it is set to the day of the release, as long as no reader has seen one. */
export const FIRST_FACE = "2027-01-01";
/** One for each day, in advance. A day that is over is never changed; new faces go to the end. */
export const FACE_PLAN: FaceId[] = ["film", "descent", "quilt", "formulas", "struck"];

/** The face of a day. After the last one that was planned they come round again, and so they do before the first. */
export function faceOn(date: string): Face {
  const n = Math.round((Date.parse(date) - Date.parse(FIRST_FACE)) / 86_400_000);
  return FACES[FACE_PLAN[((n % FACE_PLAN.length) + FACE_PLAN.length) % FACE_PLAN.length]];
}
/** Until when there is a new one each day, in words, for whoever makes the next. */
export const plannedUntil = () => short(plus(FIRST_FACE, FACE_PLAN.length - 1));
