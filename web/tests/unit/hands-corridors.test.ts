import assert from "node:assert/strict";
import test from "node:test";
import { corridor, cube, depth, doors, neighbours, nested, stepTo, through, trip, turned, visits, type Net } from "../../components/study/hands/comb-corridors/nets.ts";

const nets: Net[] = [nested(0), nested(1), nested(2), nested(3), cube];
const steps = (n: number) => corridor(nested(n)).length - 1;

/** All round trips over the first road, by trying everything. */
function trips(net: Net) {
  const next = neighbours(net);
  const size = Object.keys(next).length;
  let found = 0;
  const go = (path: string[]) => {
    const end = path[path.length - 1];
    if (path.length === size) found += next[end].includes(net.from) ? 1 : 0;
    else for (const x of next[end]) if (!path.includes(x)) go([...path, x]);
  };
  go([net.from, net.first]);
  return found;
}

test("three roads meet in every town, and every town has a place of its own", () => {
  for (const net of nets) {
    const next = neighbours(net);
    for (const t in next) assert.equal(new Set(next[t]).size, 3);
    assert.deepEqual(Object.keys(next).sort(), Object.keys(net.at).sort());
    assert.equal(new Set(Object.values(net.at).map(String)).size, Object.keys(net.at).length);
  }
  assert.equal(Object.keys(nested(4).at).length, 28);
});

test("every room is a path through all towns, and only the two ends of a corridor close", () => {
  for (const net of nets) {
    const next = neighbours(net);
    const rooms = corridor(net);
    assert.deepEqual(rooms[0], trip(net));
    assert.equal(new Set(rooms.map((r) => r.join())).size, rooms.length);
    rooms.forEach((room, i) => {
      assert.equal(new Set(room).size, Object.keys(next).length);
      room.slice(1).forEach((x, k) => assert.ok(next[room[k]].includes(x)));
      const closes = next[room[room.length - 1]].includes(net.from);
      assert.equal(closes, i === 0 || i === rooms.length - 1);
      const behind = doors(next, room).map((x) => through(room, x).join());
      assert.deepEqual(behind.sort(), [rooms[i - 1], rooms[i + 1]].filter(Boolean).map((r) => r.join()).sort());
    });
  }
});

test("the numbers of round trips over the first road are even", () => {
  assert.deepEqual(nets.map(trips), [2, 2, 2, 2, 4]);
});

test("the numbers of doors are those of the text, and each is more than twice the one before", () => {
  assert.deepEqual([0, 1, 2, 3, 4].map(steps), [1, 10, 34, 99, 275]);
});

test("the visits to the innermost piece are the visits to the middle of the net with one piece less", () => {
  for (const n of [1, 2, 3, 4]) {
    const depths = corridor(nested(n)).map((r) => depth(r[r.length - 1], n));
    const rooms = corridor(nested(n - 1));
    const next = neighbours(nested(n - 1));
    let met = rooms.filter((r) => r[r.length - 1] === "k").length;
    for (let i = 1; i < rooms.length; i++) {
      const [w, before] = [rooms[i - 1][rooms[i - 1].length - 1], rooms[i - 1].indexOf("k")];
      if (next[w].includes("k") && w !== "k" && rooms[i][before + 1] === w && rooms[i - 1][before + 1] !== w) met++;
    }
    assert.equal(visits(depths, n).length, met);
    assert.equal(met, [1, 3, 9, 26][n - 1]);
  }
});

test("a way of the reader's own grows along a road, is cut off where one goes back, and never loses its first road", () => {
  const net = nested(1);
  const next = neighbours(net);
  const given = trip(net);
  let path = given.slice(0, 2);
  for (const t of given.slice(2)) path = stepTo(next, path, t);
  assert.deepEqual(path, given);
  assert.deepEqual(stepTo(next, path, given[4]), given.slice(0, 5));
  assert.deepEqual(stepTo(next, path, given[1]), given.slice(0, 2));
  assert.deepEqual(stepTo(next, path, given[0]), path);
  assert.deepEqual(stepTo(next, given.slice(0, 2), "k"), given.slice(0, 2));
});

test("the round trip that was found, begun the other way round, is three doors longer with each piece, and three turns lead back", () => {
  for (const n of [1, 2, 3, 4, 5]) {
    const net = nested(n);
    const [first, second, third] = [0, 1, 2].reduce<string[][][]>((walks) => [...walks, corridor(net, walks.length ? turned(walks[walks.length - 1].at(-1)!) : undefined)], []);
    assert.equal(second.length - 1, 3 * n + 1);
    assert.equal(visits(second.map((r) => depth(r[r.length - 1], n)), n).length, 1);
    assert.deepEqual(turned(third.at(-1)!), first[0]);
  }
});

/** The net with four towns, and a piece with n layers in the place of each. */
function four(n: number): Net {
  const one = nested(n);
  const inner = one.roads.filter((r) => !r.some((t) => "uwz".includes(t)));
  const roads = [1, 2, 3, 4].flatMap((i) => inner.map(([a, b]): [string, string] => [`${i}${a}`, `${i}${b}`]));
  for (const [a, b] of ["1A 2A", "1B 3C", "1C 4B", "2B 4C", "2C 3A", "3B 4A"].map((r) => r.split(" "))) roads.push([`${a}1`, `${b}1`]);
  return { roads, at: {}, from: "1A1", first: "2A1" };
}

test("with a piece in the place of each of four towns no road and no direction gives a short walk", () => {
  const shortest = [1, 2].map((n) => {
    const net = four(n);
    for (const t of Object.values(neighbours(net))) assert.equal(t.length, 3);
    const key = (c: string[]) => c.map((a, i) => [a, c[(i + 1) % c.length]].sort().join("-")).sort().join();
    const seen = new Map([[key(trip(net)), trip(net)]]);
    let least = Infinity;
    for (const c of seen.values())
      c.forEach((_, i) => {
        const on = [...c.slice(i), ...c.slice(0, i)];
        for (const start of [on, turned(on)]) {
          const rooms = corridor(net, start);
          least = Math.min(least, rooms.length - 1);
          const end = rooms[rooms.length - 1];
          if (!seen.has(key(end))) seen.set(key(end), end);
        }
      });
    assert.equal(seen.size, 3);
    return least;
  });
  assert.deepEqual(shortest, [20, 60]);
});
