import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import test from "node:test";
import { lightAt, LIGHTS } from "../../lib/light.ts";

const read = (f: string) => readFileSync(path.join(process.cwd(), f), "utf8");
const values = (css: string) =>
  new Map(
    [...css.matchAll(/(--[\w-]+):\s*([^;]+);/g)].map((m) => [
      m[1],
      m[2].trim(),
    ]),
  );
const lights = read("../design/lights.css");
const base = new Map([
  ...values(read("../design/tokens.css")),
  ...values(read("app/globals.css")),
  ...values(read("app/goto.css")),
]);
const of = (l: string) => {
  const from = lights.indexOf(`html[data-light="${l}"]`);
  return from < 0
    ? new Map<string, string>()
    : values(lights.slice(from, lights.indexOf("\n  }", from)));
};

test("every hour has its light", () => {
  assert.deepEqual([0, 5, 6, 9, 10, 16, 17, 20, 21, 23].map(lightAt), [
    "night",
    "night",
    "morning",
    "morning",
    "day",
    "day",
    "evening",
    "evening",
    "night",
    "night",
  ]);
});

test("the lights only change tokens that exist, and the bar of the browser has their colour", () => {
  for (const l of ["morning", "evening", "night"] as const) {
    const own = of(l);
    assert.ok(own.size > 10, l);
    for (const k of own.keys())
      if (!["--veil", "--cast", "--lamp"].includes(k))
        assert.ok(base.has(k), `${l}: ${k}`);
    assert.equal(own.get("--air"), LIGHTS[l].top);
  }
  assert.equal(base.get("--air")!.toLowerCase(), LIGHTS.day.top);
});

test("text can be read in every light", () => {
  const lum = (hex: string) => {
    const [r, g, b] = [1, 3, 5]
      .map((i) => parseInt(hex.slice(i, i + 2), 16) / 255)
      .map((x) => (x <= 0.03928 ? x / 12.92 : ((x + 0.055) / 1.055) ** 2.4));
    return 0.2126 * r + 0.7152 * g + 0.0722 * b;
  };
  for (const l of ["morning", "day", "evening", "night"]) {
    const all = new Map([...base, ...of(l)]);
    const pairs = [
      ...[
        "--ink",
        "--ink-2",
        "--ink-3",
        "--canopy",
        "--miss",
        "--redpen",
        "--sign",
      ].flatMap((a) => ["--air", "--air-2", "--air-3"].map((b) => [a, b])),
      ...[
        ["--canopy-fg", "--canopy"],
        ["--canopy-fg", "--canopy-deep"],
        ["--air", "--canopy"],
        ["--ink", "--canopy-tint"],
        ["--ink-3", "--canopy-tint"],
        ["--ink", "--sun-soft"],
        ["--ink", "--other-soft"],
        ["--ok", "--ok-soft"],
        ["--miss", "--miss-soft"],
        ["--ink-3", "--vellum"],
        ["--ink-3", "--field"],
      ],
    ];
    for (const [a, b] of pairs) {
      const [x, y] = [lum(all.get(a)!), lum(all.get(b)!)].sort((p, q) => q - p);
      assert.ok((x + 0.05) / (y + 0.05) >= 4.5, `${l}: ${a} on ${b}`);
    }
  }
});

test("at night what words call dark, shaded, green and white is so", () => {
  const lum = (hex: string) =>
    [1, 3, 5]
      .map((i) => parseInt(hex.slice(i, i + 2), 16))
      .reduce((a, x, i) => a + x * [0.2126, 0.7152, 0.0722][i], 0);
  const rule = (mark: string) => {
    const from = lights.indexOf(`[data-light="night"] ${mark}`);
    assert.ok(from > 0, mark);
    return values(lights.slice(from, lights.indexOf("\n  }", from)));
  };
  const down = (all: Map<string, string>, ...names: string[]) =>
    names.reduce(
      (a, b) => (
        assert.ok(
          lum(all.get(a)!) > lum(all.get(b)!) + 14,
          `${a} is lighter than ${b}`,
        ),
        b
      ),
    );
  // The white, the sheet, what is shaded, the second colour, the first.
  down(
    rule(':is(.plate, .fig)[data-said~="shade"]'),
    "--air",
    "--field",
    "--moss-soft",
    "--moss",
    "--canopy",
    "--ink",
  );
  down(rule(":is(.plate, .fig):not("), "--moss", "--canopy");
  down(rule(':is(.plate, .fig)[data-said~="green"]'), "--moss", "--canopy");
});
