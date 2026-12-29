// The country of the library, computed from what rests on what. Nobody draws it: when a reading or a prerequisite is
// written, the country changes. Nothing here touches the page.
//   height    how many readings a chapter stands on, by the prerequisites of its readings
//   nearness  chapters that need one another lie close, then those of one part of a subject, then those of one subject
//   ridges    run from a chapter to the one it rests on
const Land = {};
{
  const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
  /** For each chapter the chapters it needs, with how many readings need one there, and its height. */
  Land.links = (D) => {
    const R = D.readings,
      n = D.inquiries.length,
      low = [],
      below = (i) => (low[i] ??= new Set([i, ...R[i].n.flatMap((j) => [...below(j)])]));
    const on = Array.from({ length: n }, () => new Map()),
      sum = Array(n).fill(0),
      own = Array(n).fill(0);
    R.forEach((r, i) => {
      sum[r.q] += below(i).size - 1;
      own[r.q]++;
      r.n.forEach((j) => R[j].q !== r.q && on[r.q].set(R[j].q, (on[r.q].get(R[j].q) ?? 0) + 1));
    });
    return { on, stands: sum.map((s, q) => (own[q] ? s / own[q] : 0)) };
  };
  /**
   * spots: what stands on the land: [{ s: subject, q?: chapter, on: Map(chapter -> weight), r: the room it takes }].
   * wide: how much wider than deep the land may be. Gives each a place, the heights and the shape of the land.
   */
  Land.make = (D, spots, wide = 1.6) => {
    const { on, stands } = Land.links(D),
      n = spots.length,
      at = new Map(spots.flatMap((p, k) => (p.q !== undefined ? [[p.q, k]] : [])));
    const top = Math.max(...stands),
      high = spots.map((p) => (p.q !== undefined ? (stands[p.q] / top) ** 0.7 : 0));
    // How far apart two should be: the shortest way over what needs what.
    const F = Array.from({ length: n }, (_, i) => Float64Array.from({ length: n }, (_, j) => (i === j ? 0 : 1e6))),
      tie = (a, b, d) => {
        if (d < F[a][b]) F[a][b] = F[b][a] = d;
      };
    spots.forEach((p, i) => {
      const l = p.q !== undefined ? on[p.q] : p.on,
        most = Math.max(1, ...l.values());
      l.forEach((w, q) => {
        const j = at.get(q);
        if (j !== undefined && j !== i) {
          const same = spots[j].s === p.s;
          tie(i, j, (same ? 1 : 2.6) * (1.75 - 0.75 * Math.sqrt(w / most)));
        }
      });
      for (let j = 0; j < i; j++) if (spots[j].s === p.s) tie(i, j, p.part !== undefined && spots[j].part === p.part ? 1.5 : 2.5);
    });
    for (let k = 0; k < n; k++)
      for (let i = 0; i < n; i++)
        if (F[i][k] < 1e6) for (let j = 0; j < n; j++) if (F[i][k] + F[k][j] < F[i][j]) F[i][j] = F[i][k] + F[k][j];
    const far = Math.max(...F.flatMap((r) => [...r].filter((x) => x < 1e6)));
    for (const r of F) for (let j = 0; j < n; j++) if (r[j] >= 1e6) r[j] = far * 0.8;
    // Places whose distances come as near to these as a plane allows (stress majorisation), from a start without chance.
    let X = [];
    {
      // the two strongest directions of the centred squares
      const B = F.map((r) => r.map((d) => (-d * d) / 2)),
        m = B.map((r) => r.reduce((a, b) => a + b, 0) / n),
        g = m.reduce((a, b) => a + b, 0) / n;
      B.forEach((r, i) => r.forEach((_, j) => (r[j] += g - m[i] - m[j])));
      const vec = [];
      for (let e = 0; e < 2; e++) {
        let v = Float64Array.from({ length: n }, (_, i) => Math.sin(i * 1.7 + e * 2 + 1)),
          l = 0;
        for (let t = 0; t < 90; t++) {
          vec.forEach(([u]) => {
            const d = u.reduce((a, x, i) => a + x * v[i], 0);
            v = v.map((x, i) => x - d * u[i]);
          });
          const w = B.map((r) => r.reduce((a, b, j) => a + b * v[j], 0));
          l = Math.hypot(...w);
          v = Float64Array.from(w, (x) => x / l);
        }
        vec.push([v, Math.sqrt(l)]);
      }
      X = spots.map((_, i) => vec.map(([v, l]) => v[i] * l));
    }
    const settle = (times, box) => {
      for (let t = 0; t < times; t++) {
        const Y = X.map((p, i) => {
          let x = 0,
            y = 0,
            W = 0;
          for (let j = 0; j < n; j++)
            if (j !== i) {
              const w = 1 / (F[i][j] * F[i][j]),
                dx = p[0] - X[j][0],
                dy = p[1] - X[j][1],
                d = Math.hypot(dx, dy) || 1e-6;
              x += w * (X[j][0] + (F[i][j] * dx) / d);
              y += w * (X[j][1] + (F[i][j] * dy) / d);
              W += w;
            }
          return [x / W, y / W];
        });
        X = Y;
        if (box) box();
      }
    };
    settle(140);
    // Turned so that the land rises away from the reader, and what stands lowest lies in front.
    const mid = (k) => X.reduce((a, p) => a + p[k], 0) / n,
      mx = mid(0),
      my = mid(1),
      hm = high.reduce((a, b) => a + b, 0) / n;
    let cx = 0,
      cy = 0;
    X.forEach((p, i) => {
      if (spots[i].q !== undefined) {
        cx += (p[0] - mx) * (high[i] - hm);
        cy += (p[1] - my) * (high[i] - hm);
      }
    });
    const l = Math.hypot(cx, cy) || 1,
      [c, s] = [cy / l, cx / l];
    X = X.map(([x, y]) => [(x - mx) * c - (y - my) * s, (x - mx) * s + (y - my) * c]);
    // Of the two ways to look at it, the one with the first subject on the left.
    const first = X.filter((_, i) => spots[i].s === 0);
    if (first.reduce((a, p) => a + p[0], 0) > 0) X = X.map(([x, y]) => [-x, y]);
    // Into the frame, and apart, so that everything has its own ground.
    const span = (k) => {
      const v = X.map((p) => p[k]).sort((a, b) => a - b);
      return v[Math.floor(n * 0.97)] - v[Math.floor(n * 0.03)];
    };
    const area = spots.reduce((a, p) => a + p.r * p.r * 4, 0) * 1.9,
      H = Math.sqrt(area / wide),
      W = H * wide,
      kx = W / span(0),
      ky = H / span(1);
    X = X.map(([x, y]) => [x * kx, y * ky]);
    for (let t = 0; t < 400; t++) {
      let moved = 0;
      for (let i = 0; i < n; i++)
        for (let j = 0; j < i; j++) {
          const dx = X[i][0] - X[j][0],
            dy = X[i][1] - X[j][1],
            d = Math.hypot(dx, dy) || 1e-3,
            lack = (spots[i].r + spots[j].r) * (spots[i].s === spots[j].s ? 1 : 1.35) - d;
          if (lack > 1e-3) {
            const u = (lack / d) * 0.5;
            X[i][0] += dx * u;
            X[i][1] += dy * u;
            X[j][0] -= dx * u;
            X[j][1] -= dy * u;
            moved += lack;
          }
        }
      X.forEach((p) => {
        p[0] = clamp(p[0], -W * 0.54, W * 0.54);
        p[1] = clamp(p[1], -H * 0.54, H * 0.54);
      });
      if (moved < 0.02) break;
    }
    const unit = 2 / W; // the land is two wide
    X = X.map(([x, y]) => [x * unit, y * unit]);
    const deep = H * unit,
      reach = Math.sqrt((2 * deep) / n);
    // Only links that no other chain of links already says make a ridge, and only between neighbours.
    const all = on.map((m, q) => {
      const seen = new Set(),
        go = (x) =>
          on[x].forEach((_, y) => {
            if (!seen.has(y) && y !== q) {
              seen.add(y);
              go(y);
            }
          });
      on[q].forEach((_, y) => go(y));
      return seen;
    });
    const ridges = [];
    on.forEach((m, a) =>
      m.forEach((w, b) => {
        if (at.has(a) && at.has(b) && !all[a].has(b) && stands[a] > stands[b]) ridges.push({ a: at.get(a), b: at.get(b), w });
      }),
    );
    // The shape: a slope around every chapter, a ridge along every link, then a little weather.
    const edge = reach * 1.9 + 0.04,
      gx = 150,
      x0 = Math.min(...X.map((p) => p[0])) - edge,
      x1 = Math.max(...X.map((p) => p[0])) + edge,
      y0 = Math.min(...X.map((p) => p[1])) - edge,
      y1 = Math.max(...X.map((p) => p[1])) + edge,
      step = (x1 - x0) / (gx - 1),
      gy = Math.round((y1 - y0) / step) + 1;
    let Z = new Float32Array(gx * gy);
    const Zat = (Z, x, y) => {
      const u = clamp((x - x0) / step, 0, gx - 1.001),
        v = clamp((y - y0) / step, 0, gy - 1.001),
        i = Math.floor(u),
        j = Math.floor(v),
        a = u - i,
        b = v - j,
        z = (p, q) => Z[q * gx + p];
      return (z(i, j) * (1 - a) + z(i + 1, j) * a) * (1 - b) + (z(i, j + 1) * (1 - a) + z(i + 1, j + 1) * a) * b;
    };
    const blur = () => {
      const N = Z.slice();
      for (let r = 1; r < gy - 1; r++)
        for (let k = 1; k < gx - 1; k++) {
          const i = r * gx + k;
          N[i] =
            (4 * Z[i] + 2 * (Z[i - 1] + Z[i + 1] + Z[i - gx] + Z[i + gx]) + Z[i - gx - 1] + Z[i - gx + 1] + Z[i + gx - 1] + Z[i + gx + 1]) /
            16;
        }
      Z = N;
    };
    const steep = 0.62 / reach,
      hills = spots.flatMap((p, i) => (p.q !== undefined ? [i] : [])),
      near = ridges.filter(({ a, b }) => Math.hypot(X[a][0] - X[b][0], X[a][1] - X[b][1]) < reach * 5);
    for (let r = 0; r < gy; r++)
      for (let k = 0; k < gx; k++) {
        const x = x0 + k * step,
          y = y0 + r * step;
        let z = 0,
          foot = 0;
        for (const i of hills) {
          const d = Math.hypot(x - X[i][0], y - X[i][1]);
          z = Math.max(z, high[i] + 0.1 - d * steep * (0.6 + 0.4 * high[i]));
          foot = Math.max(foot, 1 - d / (reach * 1.25));
        }
        for (const { a, b } of near) {
          const [ax, ay] = X[a],
            dx = X[b][0] - ax,
            dy = X[b][1] - ay,
            L = dx * dx + dy * dy || 1,
            t = clamp(((x - ax) * dx + (y - ay) * dy) / L, 0, 1),
            d = Math.hypot(x - ax - t * dx, y - ay - t * dy);
          z = Math.max(z, high[a] + (high[b] - high[a]) * t + 0.1 - 0.35 * t * (1 - t) * (high[a] + 0.1) - d * steep * 0.8);
        }
        for (let i = 0; i < n; i++) foot = Math.max(foot, 1 - Math.hypot(x - X[i][0], y - X[i][1]) / (reach * 1.05));
        Z[r * gx + k] = Math.max(z, 0.12 * Math.sqrt(Math.max(0, foot)));
      }
    // Whatever its neighbours do, a chapter stands exactly as high as it rests on others.
    for (let t = 0; t < 3; t++) {
      const lack = hills.map((i) => high[i] + 0.1 - Zat(Z, ...X[i]));
      for (let r = 0; r < gy; r++)
        for (let k = 0; k < gx; k++) {
          let a = 0,
            w = 0;
          hills.forEach((i, m) => {
            const d = ((x0 + k * step - X[i][0]) ** 2 + (y0 + r * step - X[i][1]) ** 2) / (reach * 0.42) ** 2;
            if (d < 9) {
              const e = Math.exp(-d);
              a += e * lack[m];
              w += e;
            }
          });
          if (w) Z[r * gx + k] += a / Math.max(1, w);
        }
      if (t < 2) blur();
    }
    for (let r = 0; r < gy; r++) for (let k = 0; k < gx; k++) if (!r || !k || r === gy - 1 || k === gx - 1) Z[r * gx + k] = 0;
    return { at: X, high, stands, ridges, deep, reach, Z: Array.from(Z, (z) => Math.round(z * 10000)), gx, gy, x0, y0, step };
  };
  Land.restore = ({ at: X, high, stands, ridges, deep, reach, Z, gx, gy, x0, y0, step }) => {
    Z = Z.map((z) => z / 10000);
    const Zat = (Z, x, y) => {
      const u = clamp((x - x0) / step, 0, gx - 1.001),
        v = clamp((y - y0) / step, 0, gy - 1.001),
        i = Math.floor(u),
        j = Math.floor(v),
        a = u - i,
        b = v - j,
        z = (p, q) => Z[q * gx + p];
      return (z(i, j) * (1 - a) + z(i + 1, j) * a) * (1 - b) + (z(i, j + 1) * (1 - a) + z(i + 1, j + 1) * a) * b;
    };
    const height = (x, y) => Zat(Z, x, y);
    return {
      at: X,
      high,
      stands,
      ridges,
      deep,
      reach,
      height,
      Z,
      gx,
      gy,
      x0,
      y0,
      step,
      rings: (z) => Land.rings(Z, gx, gy, z).map((l) => l.map(([u, v]) => [x0 + u * step, y0 + v * step])),
    };
  };
  /** The links between the chapters of a journey that no other of its links already says: [chapter, the one it needs]. */
  Land.trail = (D, want) => {
    const R = D.readings,
      on = new Map();
    for (const i of want) {
      const q = R[i].q;
      if (!on.has(q)) on.set(q, new Map());
      for (const j of R[i].n) if (R[j].q !== q && want.has(j)) on.get(q).set(R[j].q, (on.get(q).get(R[j].q) ?? 0) + 1);
    }
    // Two chapters that need one another: the way goes as most of their readings say.
    on.forEach((m, a) =>
      m.forEach((w, b) => {
        const back = on.get(b)?.get(a) ?? 0;
        if (back && (w < back || (w === back && a < b))) m.delete(b);
      }),
    );
    const out = [];
    on.forEach((m, a) =>
      m.forEach((_, b) => {
        const seen = new Set(),
          go = (x) =>
            on.get(x)?.forEach((_, y) => {
              if (y !== a && !seen.has(y)) {
                seen.add(y);
                go(y);
              }
            });
        m.forEach((_, y) => y !== b && go(y));
        if (!seen.has(b)) out.push([a, b]);
      }),
    );
    return out;
  };
  /** The closed lines at one height. */
  Land.rings = (Z, gx, gy, z) => {
    const seg = new Map(),
      key = (h, i) => (h ? i : -i - 1),
      pt = (k) => {
        const h = k >= 0,
          i = h ? k : -k - 1,
          r = Math.floor(i / gx),
          c = i % gx,
          a = Z[i],
          b = Z[h ? i + 1 : i + gx],
          t = clamp((z - a) / (b - a), 0, 1);
        return h ? [c + t, r] : [c, r + t];
      };
    for (let r = 0; r < gy - 1; r++)
      for (let c = 0; c < gx - 1; c++) {
        const i = r * gx + c,
          a = Z[i] > z,
          b = Z[i + 1] > z,
          d = Z[i + gx] > z,
          e = Z[i + gx + 1] > z,
          code = a | (b << 1) | (e << 2) | (d << 3);
        if (!code || code === 15) continue;
        const N = key(1, i),
          S = key(1, i + gx),
          W = key(0, i),
          E = key(0, i + 1),
          put = (p, q) => seg.set(p, q);
        // the higher ground always on the same side
        ({
          1: () => put(W, N),
          2: () => put(N, E),
          3: () => put(W, E),
          4: () => put(E, S),
          5: () => (put(W, N), put(E, S)),
          6: () => put(N, S),
          7: () => put(W, S),
          8: () => put(S, W),
          9: () => put(S, N),
          10: () => (put(N, E), put(S, W)),
          11: () => put(S, E),
          12: () => put(E, W),
          13: () => put(E, N),
          14: () => put(N, W),
        })[code]();
      }
    const out = [];
    while (seg.size) {
      const [s] = seg.keys(),
        l = [];
      let k = s;
      while (seg.has(k)) {
        const nx = seg.get(k);
        seg.delete(k);
        l.push(pt(k));
        k = nx;
      }
      if (l.length > 5) out.push(l);
    }
    return out;
  };
}
export { Land };
