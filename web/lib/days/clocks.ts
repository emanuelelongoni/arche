/** Places round the Earth, each three hours ahead of the one before it. The last is a neighbour of the first. */
export const PLACES = 8;
export const APART = 24 / PLACES;
/** By how many hours each clock and the next one disagree. Whatever the clocks show, this adds up to 24. */
export const quarrels = (hours: number[]) => hours.map((h, i) => APART - (hours[(i + 1) % hours.length] - h));
