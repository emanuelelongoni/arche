// The way from one view to another that feels shortest: out, across, in.
// J. J. van Wijk and W. A. A. Nuij, "Smooth and efficient zooming and panning", 2003.

export interface View {
  x: number;
  y: number;
  /** Screen pixels per unit. */
  k: number;
}

export interface Flight {
  length: number;
  at(t: number): View;
}

const RHO = 1.3;

export function fly(a: View, b: View, width: number): Flight {
  const w0 = width / a.k;
  const w1 = width / b.k;
  const dx = b.x - a.x;
  const dy = b.y - a.y;
  const d2 = dx * dx + dy * dy;
  const rho2 = RHO * RHO;
  if (d2 < 1e-6 * w0 * w0) {
    const S = Math.log(w1 / w0) / RHO;
    return { length: Math.abs(S), at: (t) => ({ x: a.x + t * dx, y: a.y + t * dy, k: width / (w0 * Math.exp(RHO * t * S)) }) };
  }
  const d1 = Math.sqrt(d2);
  const b0 = (w1 * w1 - w0 * w0 + rho2 * rho2 * d2) / (2 * w0 * rho2 * d1);
  const b1 = (w1 * w1 - w0 * w0 - rho2 * rho2 * d2) / (2 * w1 * rho2 * d1);
  const r0 = Math.log(Math.sqrt(b0 * b0 + 1) - b0);
  const r1 = Math.log(Math.sqrt(b1 * b1 + 1) - b1);
  const S = (r1 - r0) / RHO;
  return {
    length: Math.abs(S),
    at: (t) => {
      if (t >= 1) return b;
      const s = t * S;
      const c0 = Math.cosh(r0);
      const u = (w0 / (rho2 * d1)) * (c0 * Math.tanh(RHO * s + r0) - Math.sinh(r0));
      return { x: a.x + u * dx, y: a.y + u * dy, k: width / ((w0 * c0) / Math.cosh(RHO * s + r0)) };
    },
  };
}
