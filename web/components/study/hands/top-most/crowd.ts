/** A crowd walks with all strides from 1 to b = 1 + w/100. After n steps it covers the places from n to bn. */
export const closes = (w: number) => Math.ceil(100 / w);
/** With how many steps a place is reached, or 0 if no stride of the crowd reaches it. For a whole number w >= 1 and a place in hundredths, as the tool uses them: the place is rounded to hundredths. */
export function steps(w: number, place: number) {
  const t = Math.round(place * 100);
  const n = Math.floor(t / 100);
  return n >= 1 && n * (100 + w) >= t ? n : 0;
}
