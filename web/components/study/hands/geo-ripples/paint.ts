import { cross, slopes, type Ring } from "./ripples.ts";

export interface Surface {
  nu: number;
  nv: number;
  at: Float64Array;
  /** The unit normal at each point. */
  normal: Float32Array;
  /** The greatest distance from the middle. */
  size: number;
}

export function surface(ring: Ring): Surface {
  const { nu, nv, at } = ring;
  const normal = new Float32Array(at.length);
  let size = 0;
  for (let i = 0; i < nu; i++)
    for (let j = 0; j < nv; j++) {
      const [a, b] = slopes(ring, i, j);
      const n = cross(a, b);
      const l = Math.hypot(...n) || 1;
      const k = 3 * (i * nv + j);
      normal.set([n[0] / l, n[1] / l, n[2] / l], k);
      size = Math.max(size, Math.hypot(at[k], at[k + 1], at[k + 2]));
    }
  return { nu, nv, at, normal, size };
}

const DARK = [30, 58, 44];
const LIGHT = [240, 247, 226];
const LAMP = [-0.42, 0.55, 0.72];

/** Draw the surface as seen from the front, turned about its axis and then tilted. Every small triangle is filled, and at each place of the picture the nearest one counts. */
export function paint(canvas: HTMLCanvasElement, s: Surface, turn: number, tilt: number) {
  const ctx = canvas.getContext("2d");
  if (!ctx) return;
  const { width: W, height: H } = canvas;
  const n = s.nu * s.nv;
  const [px, py, pz, light] = [new Float32Array(n), new Float32Array(n), new Float32Array(n), new Float32Array(n)];
  const [c, d, e, f] = [Math.cos(turn), Math.sin(turn), Math.cos(tilt), Math.sin(tilt)];
  const scale = (0.47 * Math.min(W, H * 1.1)) / s.size;
  for (let k = 0; k < n; k++) {
    const [x, y, z] = [s.at[3 * k], s.at[3 * k + 1], s.at[3 * k + 2]];
    const [a, b, g] = [s.normal[3 * k], s.normal[3 * k + 1], s.normal[3 * k + 2]];
    const back = d * x + c * y;
    px[k] = W / 2 + scale * (c * x - d * y);
    py[k] = H / 2 - scale * (e * back + f * z);
    pz[k] = e * z - f * back;
    const nb = d * a + c * b;
    const [u, v, w] = [c * a - d * b, e * nb + f * g, e * g - f * nb];
    // Only the side that faces us is seen, whichever it is.
    const lit = (w < 0 ? -1 : 1) * (LAMP[0] * u + LAMP[1] * v + LAMP[2] * w);
    light[k] = 0.16 + 0.84 * Math.max(0, lit) + 0.12 * Math.max(0, -lit);
  }
  const depth = new Float32Array(W * H).fill(-Infinity);
  const image = ctx.createImageData(W, H);
  const fill = (a: number, b: number, g: number) => {
    const [ax, ay] = [px[a], py[a]];
    const area = (px[b] - ax) * (py[g] - ay) - (px[g] - ax) * (py[b] - ay);
    if (!area) return;
    const [x0, x1] = [Math.max(0, Math.ceil(Math.min(ax, px[b], px[g]))), Math.min(W - 1, Math.floor(Math.max(ax, px[b], px[g])))];
    const [y0, y1] = [Math.max(0, Math.ceil(Math.min(ay, py[b], py[g]))), Math.min(H - 1, Math.floor(Math.max(ay, py[b], py[g])))];
    for (let y = y0; y <= y1; y++)
      for (let x = x0; x <= x1; x++) {
        const p = ((x - ax) * (py[g] - ay) - (px[g] - ax) * (y - ay)) / area;
        const q = ((px[b] - ax) * (y - ay) - (x - ax) * (py[b] - ay)) / area;
        if (p < -1e-4 || q < -1e-4 || p + q > 1.0001) continue;
        const z = pz[a] + p * (pz[b] - pz[a]) + q * (pz[g] - pz[a]);
        const at = y * W + x;
        if (z <= depth[at]) continue;
        depth[at] = z;
        const l = Math.min(1, light[a] + p * (light[b] - light[a]) + q * (light[g] - light[a]));
        for (let i = 0; i < 3; i++) image.data[4 * at + i] = DARK[i] + l * (LIGHT[i] - DARK[i]);
        image.data[4 * at + 3] = 255;
      }
  };
  for (let i = 0; i < s.nu; i++)
    for (let j = 0; j < s.nv; j++) {
      const [i1, j1] = [(i + 1) % s.nu, (j + 1) % s.nv];
      const [a, b, g, h] = [i * s.nv + j, i1 * s.nv + j, i1 * s.nv + j1, i * s.nv + j1];
      fill(a, b, g);
      fill(a, g, h);
    }
  ctx.putImageData(image, 0, 0);
}
