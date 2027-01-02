import { FORBIDDEN, possible, shared } from "./game-rules.ts";

/** The secret is a set of lamps, a question is a set of lamps too, and the answer is 1 if they have an odd number of lamps in common. */
export const answer = (secret: number, question: number) => shared(secret, question) % 2;
/** Every set on n lamps that gives the same answers as the secret. */
export const left = (n: number, questions: number[], secret: number) => Array.from({ length: 1 << n }, (_, m) => m).filter((m) => questions.every((q) => answer(m, q) === answer(secret, q)));
/** Which of the questions one adds to get the answer to this one, or undefined if one cannot know it. */
export const known = (questions: number[], question: number) => possible(questions).get(question);
/** Does one know whether lamp 1 is marked? */
export const settled = (questions: number[]) => known(questions, FORBIDDEN) !== undefined;
