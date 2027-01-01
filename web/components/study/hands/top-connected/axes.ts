export type V = [number, number, number];
const RAD = Math.PI / 180;
/** The unit vector at a height above the equator and a place around the upright axis, in degrees. */
export const unit = (up: number, round: number): V => [Math.cos(up * RAD) * Math.cos(round * RAD), Math.cos(up * RAD) * Math.sin(round * RAD), Math.sin(up * RAD)];
/** Turn about the upright axis. */
export const about = ([x, y, z]: V, deg: number): V => [x * Math.cos(deg * RAD) - y * Math.sin(deg * RAD), x * Math.sin(deg * RAD) + y * Math.cos(deg * RAD), z];
/** For unit vectors u and v: do they span the same line, up to rounding? */
export const same = (u: V, v: V) => Math.abs(Math.abs(u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) - 1) < 1e-9;
/** Seen from a little above: right, up, and towards the eye. */
export const seen = ([x, y, z]: V, tilt = 22): V => [y, z * Math.cos(tilt * RAD) - x * Math.sin(tilt * RAD), x * Math.cos(tilt * RAD) + z * Math.sin(tilt * RAD)];
