import { Way } from "./way.js";

// Several goals at once: one plan, in which each reading stands once, however many goals it serves. Nothing here touches the page.
const Plan = {};
{
  /**
   * R: readings. goals: [{ id, want, order }] in the reader's order. has: whether a reading is done. rest: ids that wait.
   * one: one goal after the other. Gives the lanes, the readings in the order in which they come, and what is shared.
   */
  Plan.make = (R, goals, has, { rest = [], one = false } = {}) => {
    const lanes = goals.map((g) => ({ ...g, left: g.order.filter((i) => !has(i)) }));
    const minutes = (l) => l.reduce((a, i) => a + R[i].m, 0);
    lanes.forEach((l) => (l.state = !l.left.length ? "reached" : rest.includes(l.id) ? "rest" : "open"));
    // A goal wholly on the way to another is a station there, and takes no turns. Of two equal ones the first leads.
    const live = lanes.filter((l) => l.state === "open");
    live.forEach((l, k) => {
      const host = live.find(
        (h, j) => h !== l && h.state !== "within" && l.left.every((i) => h.want.has(i)) && (h.left.length > l.left.length || j < k),
      );
      if (host) ((l.state = "within"), (l.host = host.id));
    });
    const run = live.filter((l) => l.state === "open"),
      on = live.filter((l) => l.state !== "rest");
    // Fix the suggested traversal before applying completion marks. Checking
    // the current item, or revisiting a later one, cannot change its neighbours.
    const route = goals.filter((l) => !rest.includes(l.id));
    const sequence = route.length <= 1 ? route[0]?.order ?? [] : walk(R, route, one);
    const out = sequence.filter((i) => !has(i));
    const serves = (i) => on.filter((l) => l.want.has(i));
    // When each is reached, if everything goes on in this order.
    let sum = 0;
    const at = new Map();
    out.forEach((i, k) => {
      sum += R[i].m;
      at.set(i, [k + 1, sum]);
    });
    lanes.forEach((l) => {
      l.shared = l.left.filter((i) => on.some((x) => x !== l && x.left.includes(i)));
      l.minutes = minutes(l.left);
      if (l.state === "open" || l.state === "within") {
        const e = l.left.map((i) => at.get(i)).reduce((a, b) => (b[0] > a[0] ? b : a));
        l.after = e[0];
        l.until = e[1];
      }
    });
    const twice = out.filter((i) => serves(i).length > 1),
      sole = on.reduce((a, l) => a + l.minutes, 0);
    return { lanes, run, sequence, order: out, serves: (i) => serves(i).map((l) => l.id), minutes: sum, saved: sole - sum, shared: twice };
  };
  function walk(R, goals, one) {
    const run = goals.filter((l, k) => !goals.some((h, j) =>
      h !== l && (h.order.length > l.order.length || (h.order.length === l.order.length && j < k)) && l.order.every((i) => h.want.has(i))));
    const all = new Set(run.flatMap((l) => l.order));
    const serves = (i) => goals.filter((l) => l.want.has(i));
    // Taking turns: the goal that has waited longest is next; a chapter is kept together for about three readings, and no
    // one or two of it are left behind. What serves several comes first, but after three such readings one of the goal's own.
    const done = new Set(),
      out = [],
      waited = new Map(run.map((l, k) => [l, run.length - k])),
      open = (i) => all.has(i) && !done.has(i) && Way.before(R[i]).every((j) => done.has(j) || !all.has(j));
    let lane = null,
      streak = 0,
      common = 0;
    const ready = (l) => l.order.filter(open);
    while (out.length < all.size) {
      const able = run.filter((l) => l.order.some(open));
      const last = out.at(-1),
        rest3 = lane ? lane.order.filter((i) => !done.has(i) && last !== undefined && R[i].q === R[last].q) : [],
        stay = lane && able.includes(lane) && rest3.some(open) && (streak < 3 || rest3.length <= 2);
      if (!stay) {
        lane = one ? able[0] : able.reduce((a, b) => (waited.get(b) > waited.get(a) ? b : a));
        streak = 0;
      }
      const l = ready(lane),
        same = l.filter((i) => last !== undefined && R[i].q === R[last].q),
        from = stay || (one && same.length) ? same : l;
      const n = (i) => serves(i).length,
        own = common > 2 && !one ? from.filter((i) => n(i) === 1) : [],
        i = own.length ? own[0] : from.reduce((a, b) => (n(b) > n(a) ? b : a));
      common = run.length > 1 && n(i) > 1 ? common + 1 : 0;
      out.push(i);
      done.add(i);
      streak++;
      run.forEach((x) => waited.set(x, x.want.has(i) ? 0 : waited.get(x) + 1));
    }
    return out;
  }

  /** The order in rows: readings of one chapter that follow one another, and all the goals they serve. */
  Plan.rows = (R, plan) => {
    const rows = [];
    for (const i of plan.order) {
      const s = plan.serves(i),
        l = rows.at(-1);
      if (l?.q === R[i].q) (l.read.push(i), (l.for = [...new Set([...l.for, ...s])]));
      else rows.push({ q: R[i].q, for: s, read: [i] });
    }
    return rows;
  };
  /** What another goal would add to a plan. */
  Plan.adds = (plan, g, has) => {
    const there = new Set(plan.order),
      left = g.order.filter((i) => !has(i));
    return {
      left,
      fresh: left.filter((i) => !there.has(i)),
      host: left.length ? plan.run.find((l) => left.every((i) => l.want.has(i))) : null,
      holds: plan.run.filter((l) => l.left.length && l.left.every((i) => g.want.has(i))),
    };
  };
}

export { Plan };
