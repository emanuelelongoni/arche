// The way to a goal, and its picture. Nothing here touches the page.
const Way = {};
{
  // A synthesis follows the relevant branches when both are in the path.
  // Choosing it alone does not enrol the reader in every one of them.
  Way.before = (r) => r.after ? r.n.concat(r.after) : r.n;
  /** The readings that some stand on, themselves included. */
  Way.below = (R, from) => {
    const out = new Set();
    const go = (i) => {
      if (!out.has(i)) {
        out.add(i);
        R[i].n.forEach(go);
      }
    };
    from.forEach(go);
    return out;
  };
  /** Each reading after those it needs, and as many as possible of one question in a row: a stage. */
  Way.stages = (R, want, aims = [], early = false) => {
    const left = new Set(want),
      done = new Set(),
      out = [];
    const aim = new Set(aims.map((i) => R[i].q));
    while (left.size) {
      let best = null;
      for (const q of new Set([...left].map((i) => R[i].q))) {
        const row = [],
          has = new Set(done),
          // Entries are materialised on demand. Their catalogue order is
          // stable even when other paths were previewed earlier.
          own = [...left].filter((i) => R[i].q === q).sort((a, b) => (R[a].entry ?? a) - (R[b].entry ?? b));
        for (let more = true; more;) {
          more = false;
          for (const i of own)
            if (!has.has(i) && Way.before(R[i]).every((j) => has.has(j) || !want.has(j))) {
              has.add(i);
              row.push(i);
              more = true;
            }
        }
        if (!row.length) continue;
        const worth = row.length + (row.length === own.length ? 10 : 0) + (aim.has(q) ? (early ? 100 : -100) : 0) - q / 1000;
        if (!best || worth > best.worth) best = { q, row, worth };
      }
      const last = out.at(-1);
      if (last && last.q === best.q) last.read.push(...best.row);
      else out.push({ q: best.q, read: best.row });
      best.row.forEach((i) => (left.delete(i), done.add(i)));
    }
    return out;
  };
  /** A whole subject: its chapters in the order of the plan, and what they need of others only when it is needed. */
  Way.course = (R, own) => {
    const done = new Set(),
      out = [];
    for (const q of new Set(own.map((i) => R[i].q))) {
      const want = Way.below(
        R,
        own.filter((i) => R[i].q === q),
      );
      done.forEach((i) => want.delete(i));
      for (const s of Way.stages(
        R,
        want,
        own.filter((i) => R[i].q === q),
        true,
      )) {
        const last = out.at(-1);
        if (last?.q === s.q) last.read.push(...s.read);
        else out.push(s);
        s.read.forEach((i) => done.add(i));
      }
    }
    return out;
  };
  /** What each stage needs of the others, without what already follows. */
  Way.edges = (R, S) => {
    const at = new Map();
    S.forEach((s, k) => s.read.forEach((i) => at.set(i, k)));
    const up = S.map(
      (s, k) =>
        new Set([...s.read.flatMap((i) => Way.before(R[i]).map((j) => at.get(j))), ...(s.on ?? [])].filter((x) => x !== undefined && x !== k)),
    );
    const all = [];
    S.forEach((_, k) => {
      all[k] = new Set();
      for (const j of up[k]) {
        all[k].add(j);
        all[j].forEach((x) => all[k].add(x));
      }
    });
    return S.map((_, k) => [...up[k]].filter((j) => ![...up[k]].some((x) => x !== j && all[x].has(j))));
  };
  /** Places for the stages: the goal on top, what needs nothing at the foot. Lines run through free places. */
  Way.layout = (needs, { w, h, gap, row, most, thin = 12 }) => {
    const n = needs.length,
      lv = [];
    needs.forEach((l, k) => (lv[k] = l.length ? 1 + Math.max(...l.map((j) => lv[j])) : 0));
    if (most) {
      // At most so many beside one another: whoever comes later in the order stands higher.
      const on = [];
      needs.forEach((l, k) => {
        let y = l.length ? 1 + Math.max(...l.map((j) => lv[j])) : 0;
        while ((on[y] ?? 0) >= most) y++;
        lv[k] = y;
        on[y] = (on[y] ?? 0) + 1;
      });
      // Then each goes up to where it is first wanted, as far as a row has room, so that lines stay short.
      for (let k = n - 1; k >= 0; k--) {
        const over = needs.flatMap((l, i) => (l.includes(k) ? [lv[i]] : []));
        if (!over.length) continue;
        let y = Math.min(...over) - 1;
        while (y > lv[k] && on[y] >= most) y--;
        if (y > lv[k]) (on[lv[k]]--, (on[y] = (on[y] ?? 0) + 1), (lv[k] = y));
      }
      const used = [...new Set(lv)].sort((a, b) => a - b);
      lv.forEach((y, k) => (lv[k] = used.indexOf(y)));
    }
    // A stage that nothing below it holds goes up to where it is wanted, so that lines stay short.
    const over = needs.map((_, k) => needs.flatMap((l, i) => (l.includes(k) ? [i] : [])));
    if (!most) for (let k = n - 1; k >= 0; k--)
      if (!needs[k].length && over[k].length) lv[k] = Math.max(0, Math.min(...over[k].map((i) => lv[i])) - 1);
    const top = Math.max(...lv),
      N = needs.map((_, k) => ({ k, lv: lv[k], w, up: [], dn: [], x: 0 }));
    const rows = Array.from({ length: top + 1 }, () => []);
    N.forEach((v) => rows[v.lv].push(v));
    const lines = [];
    needs.forEach((l, k) =>
      l.forEach((j) => {
        const via = [N[j]];
        for (let y = lv[j] + 1; y < lv[k]; y++) {
          const v = { lv: y, w: thin, up: [], dn: [], x: 0 };
          rows[y].push(v);
          via.push(v);
        }
        via.push(N[k]);
        for (let i = 1; i < via.length; i++) (via[i].dn.push(via[i - 1]), via[i - 1].up.push(via[i]));
        lines.push({ from: j, to: k, via });
      }),
    );
    const mean = (l) => l.reduce((a, v) => a + v.x, 0) / l.length;
    const pack = (r) => {
      let x = 0;
      r.forEach((v) => {
        v.x = x + v.w / 2;
        x += v.w + gap;
      });
      const m = (x - gap) / 2;
      r.forEach((v) => (v.x -= m));
    };
    const cross = () => {
      let c = 0;
      for (let y = 1; y <= top; y++) {
        const e = rows[y].flatMap((v, a) => v.dn.map((u) => [a, rows[y - 1].indexOf(u)]));
        for (let i = 0; i < e.length; i++) for (let j = 0; j < i; j++) if ((e[i][0] - e[j][0]) * (e[i][1] - e[j][1]) < 0) c++;
      }
      return c;
    };
    rows.forEach(pack);
    let best = rows.map((r) => [...r]),
      least = cross();
    for (let t = 0; t < 28 && least; t++) {
      const down = t % 2;
      for (const r of down ? [...rows].reverse() : rows) {
        const key = new Map(r.map((v) => [v, (down ? v.up : v.dn).length ? mean(down ? v.up : v.dn) : v.x]));
        r.sort((a, b) => key.get(a) - key.get(b));
        pack(r);
      }
      const c = cross();
      if (c < least) ((least = c), (best = rows.map((r) => [...r])));
    }
    best.forEach((r, y) => {
      rows[y] = r;
      pack(r);
    });
    // Then each moves to the middle of its neighbours, as far as the order leaves room.
    for (let t = 0; t < 60; t++)
      for (const r of t % 2 ? [...rows].reverse() : rows) {
        const wish = r.map((v) => {
          const l = [...v.up, ...v.dn];
          return l.length ? mean(l) : v.x;
        });
        r.forEach((v, i) => (v.x = wish[i]));
        for (let u = 0; u < 12; u++)
          for (let i = 1; i < r.length; i++) {
            const lack = (r[i].w + r[i - 1].w) / 2 + gap - (r[i].x - r[i - 1].x);
            if (lack > 0.1) ((r[i].x += lack / 2), (r[i - 1].x -= lack / 2));
          }
        if (t % 4 < 2) for (let i = 1; i < r.length; i++) r[i].x = Math.max(r[i].x, r[i - 1].x + (r[i].w + r[i - 1].w) / 2 + gap);
        else for (let i = r.length - 2; i >= 0; i--) r[i].x = Math.min(r[i].x, r[i + 1].x - (r[i].w + r[i + 1].w) / 2 - gap);
      }
    const all = rows.flat(),
      lo = Math.min(...all.map((v) => v.x - v.w / 2)),
      hi = Math.max(...all.map((v) => v.x + v.w / 2));
    all.forEach((v) => {
      v.x -= lo;
      v.y = (top - v.lv) * row + h / 2;
    });
    return {
      width: hi - lo,
      height: top * row + h,
      lv,
      at: N.map((v) => [v.x, v.y]),
      lines: lines.map(({ from, to, via }) => ({ from, to, pts: via.map((v) => [v.x, v.y]) })),
    };
  };
  /** A line that grows from the foot, upright at each point it passes. */
  Way.curve = (pts, h = 0) => {
    const p = pts.map(([x, y], i) => [x, y + (i === 0 ? -h / 2 : i === pts.length - 1 ? h / 2 : 0)]);
    let d = `M${p[0][0].toFixed(1)} ${p[0][1].toFixed(1)}`;
    for (let i = 1; i < p.length; i++) {
      const [a, b] = [p[i - 1], p[i]],
        m = (a[1] + b[1]) / 2;
      d += `C${a[0].toFixed(1)} ${m.toFixed(1)} ${b[0].toFixed(1)} ${m.toFixed(1)} ${b[0].toFixed(1)} ${b[1].toFixed(1)}`;
    }
    return d;
  };
}

export { Way };
