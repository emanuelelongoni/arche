/** A ball of a few even shells. The borders are parts of 6371 kilometres, and the densities are in grams for a cubic centimetre. */
export const KM = 6371;
export const BORDERS = [0, 1740 / KM, 3480 / KM, 5700 / KM, 1];
/** (4π/3)·G·R for a density of 1 g/cm³, in metres per second in each second. */
const UNIT = ((4 * Math.PI) / 3) * 6.6743e-11 * 1000 * KM * 1000;

/** The mass inside the distance r, in units of a ball of the density 1 and the radius 1. */
export const inside = (rho: readonly number[], r: number) => rho.reduce((m, d, i) => m + d * (Math.max(0, Math.min(r, BORDERS[i + 1]) ** 3 - BORDERS[i] ** 3) || 0), 0);
/** The mean density of what is nearer to the centre than r. */
export const mean = (rho: readonly number[], r: number) => inside(rho, Math.min(r, 1)) / Math.min(r, 1) ** 3;
/** The pull at the distance r from the centre. */
export const pull = (rho: readonly number[], r: number) => (r > 0 ? (UNIT * inside(rho, r)) / (r * r) : 0);
/** The density just below the distance r, and 0 outside. */
export const density = (rho: readonly number[], r: number) => (r > 1 + 1e-9 ? 0 : rho[Math.max(0, BORDERS.findIndex((b) => b >= r - 1e-9) - 1)]);
