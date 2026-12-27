// Cutting a net of triangles from the centres, with the corners of the first net in which each new corner lies.
export interface Corner {
  at: [number, number];
  /** The corners of the smallest simplex of the first net that contains it, in their order. */
  of: number[];
}
export interface Net {
  corners: Corner[];
  /** The corners of each triangle, against the clock. */
  triangles: [number, number, number][];
}
const round = (x: number) => Math.round(x * 100) / 100;

/** Each triangle is cut into six by its middle lines. The old corners keep their numbers. */
export function cut(net: Net): Net {
  const corners = [...net.corners];
  const known = new Map<string, number>();
  const centre = (...c: number[]) => {
    const key = [...c].sort((x, y) => x - y).join();
    if (!known.has(key)) {
      known.set(key, corners.length);
      const old = c.map((i) => net.corners[i]);
      corners.push({ at: [0, 1].map((k) => round(old.reduce((s, o) => s + o.at[k], 0) / c.length)) as [number, number], of: [...new Set(old.flatMap((o) => o.of))].sort((x, y) => x - y) });
    }
    return known.get(key)!;
  };
  const triangles = net.triangles.flatMap((t) => {
    const m = centre(...t);
    return t.flatMap((x, i): [number, number, number][] => {
      const y = t[(i + 1) % 3];
      const e = centre(x, y);
      return [[x, e, m], [e, y, m]];
    });
  });
  return { corners, triangles };
}

/** The triangles with three different labels, in the same sense as 0, 1, 2 in the large triangle and in the other sense. */
export function rooms(net: Net, labels: readonly number[]) {
  const sense = net.triangles.map((t) => {
    const [x, y, z] = t.map((i) => labels[i]);
    return x === y || y === z || z === x ? 0 : (y - x + 3) % 3 === 1 ? 1 : -1;
  });
  return { sense, same: sense.filter((s) => s > 0).length, other: sense.filter((s) => s < 0).length };
}
