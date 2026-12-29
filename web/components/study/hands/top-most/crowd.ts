/** A crowd walks with all strides from 1 to b = 1 + w/100. After n steps it covers the places from n to bn. */
export const closes = (w: number) => Math.ceil(100 / w);
/** With how many steps a place is reached, or 0 if no stride of the crowd reaches it. */
export function steps(w: number, place: number) {
  const n = Math.floor(place + 1e-9);
  return n >= 1 && n * (100 + w) >= place * 100 - 1e-7 ? n : 0;
}
