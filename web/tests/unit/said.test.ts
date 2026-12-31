import assert from "node:assert/strict";
import test from "node:test";
import {
  marked,
  saidOfFigure,
  saidOfPiece,
  saidOfWords,
  wordsOf,
} from "../../lib/said.ts";

const svg = (...inks: string[]) =>
  `<svg class="fig">${inks.map((c) => `<circle class="${c}"/>`).join("")}</svg>`;

test("a figure is free to turn unless its words name a shade", () => {
  assert.equal(
    saidOfFigure(
      svg("a", "b", "c"),
      "The multiples of three, moved by 0, by 1 and by 2.",
    ),
    "",
  );
  assert.equal(
    saidOfFigure(
      svg("a", "b"),
      "The dark dots are $H$, the light ones the rest.",
    ),
    "",
  );
  assert.equal(
    saidOfFigure(svg("a", "c"), "The dark points are the zeros."),
    "filled",
  );
  assert.equal(
    saidOfFigure(
      svg("a", "c"),
      "The dark points are the zeros, the hollow ones the poles.",
    ),
    "",
  );
  assert.equal(
    saidOfFigure(svg("a", "c"), "The black cell is the first one."),
    "shade",
  );
  assert.equal(
    saidOfFigure(svg("l"), "A light curve, and a dark one close to it."),
    "shade",
  );
});

test("green is kept where the text calls something green", () => {
  assert.equal(
    saidOfFigure(svg("a"), "The first three.", "Now move the green point."),
    "green",
  );
  assert.match(
    marked(svg("a"), "In green its image."),
    /^<svg data-said="green" /,
  );
});

test("light that shines is not a colour, and code is not words", () => {
  assert.equal(saidOfWords("so its light is ten times the other"), "");
  assert.equal(
    saidOfWords(
      wordsOf(
        'import { white } from "./x";\nconst c = "dot--pale"; // dark\n<p>Move it.</p>',
      ),
    ),
    "",
  );
  assert.equal(saidOfWords(wordsOf("<p>The dark point is 0.</p>")), "shade");
});

test("the golden ratio is no colour", () => {
  assert.equal(
    saidOfPiece(":::try golden\nThe golden ratio is the limit."),
    "",
  );
  assert.equal(saidOfPiece("The golden line is the axis."), "shade");
});
