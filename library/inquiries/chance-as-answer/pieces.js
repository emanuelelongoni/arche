// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
const path = (points) => `M${points.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`;
const many = (n) => String(Math.round(n)).replace(/\B(?=(\d{3})+$)/g, " ");
const percent = (x, d = 0) => `${(100 * x).toFixed(d)}%`;
let seed = 20261230;
const fresh = () => X.dice((seed = (seed * 48271) % 2147483647));
const set = (s, v) => (s.querySelector("input").value = v);

export const pieces = {
  days(box) {
    let who = "first";
    const svg = picture(box, "-22 0 662 210", "Seventy days with their forecasts"), g = group(svg), says = line(), x = (d) => 40 + 8.5 * d;
    const draw = () => {
      const q = X.forecasters[who];
      g.replaceChildren();
      for (const v of [0, 0.5, 1]) (S("line", { x1: 38, x2: 636, y1: 186 - 160 * v, y2: 186 - 160 * v, class: "days__level" }, g), text(g, 32, 192 - 160 * v, percent(v), "tick__up"));
      X.DAYS.forEach((d) => S("rect", { x: x(d), y: 182 - 160 * q[d], width: 7, height: 4 + 160 * q[d], class: X.rain[d] ? "days__wet" : "days__dry" }, g));
      says.innerHTML = X.promises(q, X.rain).map(([v, n, r]) => `Said <b>${percent(v)}</b> on ${n} days, and it rained on ${r} of them, which is <b>${percent(r / n)}</b>.`).join("<br>");
    };
    box.append(el('<p class="key"><span class="key__wet">rain</span> <span class="key__dry">no rain</span></p>'), says, choice([["first", "The first"], ["second", "The second"], ["third", "The third"]], who, (v) => ((who = v), draw())));
    draw();
  },

  pay(box) {
    let rule = "distance", p = 0.7, q = 0.5;
    const svg = picture(box, "0 0 640 270", "The mean charge for each forecast"), g = group(svg), says = line(), x = (v) => 52 + 560 * v, y = (c) => 226 - 200 * Math.min(1.1, c);
    const draw = () => {
      const f = (v) => X.meanCharge(rule, p, v), qs = X.range(199).map((i) => (i + 1) / 200), most = f(q);
      g.replaceChildren();
      S("line", { x1: x(p), x2: x(p), y1: 6, y2: 226, class: "pay__belief" }, g);
      S("path", { d: path(qs.map((v) => [x(v), y(f(v))])), class: "pay__curve" }, g);
      S("line", { x1: 52, x2: 612, y1: 226, y2: 226, class: "tick__axis" }, g);
      for (const v of [0, 0.5, 1]) text(g, x(v), 256, percent(v), "tick__name");
      S("circle", { cx: x(q), cy: y(most), r: 9, class: "pay__you" }, g);
      const good = Math.abs(p - 0.5) < 1e-9 && rule === "distance" ? null : rule === "distance" ? +(p > 0.5) : p;
      says.innerHTML = `You believe in ${percent(p)} and say ${percent(q)}. On average you pay <b>${most.toFixed(3)}</b>. ${good === null ? "Here every forecast costs the same." : Math.abs(good - q) < 0.006 || (rule === "distance" && Math.abs(good - q) < 0.011) ? "Nothing costs less." : "There is something cheaper."}`;
    };
    box.append(says, choice([["distance", "The distance $|x - q|$"], ["square", "The square $(x - q)^2$"], ["log", "The logarithm"]], rule, (v) => ((rule = v), draw())), slider("What you believe", 0.05, 0.95, 0.05, p, (v) => ((p = v), draw())), slider("What you say", 0.01, 0.99, 0.01, q, (v) => ((q = v), draw())));
    draw();
  },

  crowd(box) {
    let k = 10, a = 0.9, b = 0.05;
    const svg = picture(box, "0 0 640 400", "A thousand people, ill and healthy, with and without an alarm"), g = group(svg), says = line(), at = (i) => [12.8 + 15.75 * (i % 40), 14 + 15.4 * Math.floor(i / 40)];
    const draw = () => {
      const ill = k, hit = Math.round(ill * a), alarm = Math.round((1000 - ill) * b), kinds = [[hit, "crowd__hit"], [ill - hit, "crowd__missed"], [alarm, "crowd__false"], [1000 - ill - alarm, "crowd__well"]];
      g.replaceChildren();
      let i = 0;
      for (const [n, cls] of kinds) for (let j = 0; j < n; j++) ((p) => S("circle", { cx: p[0], cy: p[1], r: 6, class: cls }, g))(at(i++));
      const p = k / 1000;
      says.innerHTML = `Of 1000 people <b>${k}</b> ${k === 1 ? "is" : "are"} ill. The odds are ${k} : ${1000 - k}, and an alarm multiplies them by <b>${b ? (a / b).toFixed(1) : "more than any number"}</b>. Somebody with an alarm is ill with the chance <b>${percent(X.after(p, a, b), 1)}</b>.`;
    };
    box.append(el('<p class="key"><span class="key__hit">ill, alarm</span> <span class="key__missed">ill, no alarm</span> <span class="key__false">healthy, alarm</span> <span class="key__well">healthy, no alarm</span></p>'), says, choice([[1, "$1$ ill in $1000$"], [10, "$10$"], [100, "$100$"], [300, "$300$"]], k, (v) => ((k = v), draw())), slider("Finds of the ill", 0.5, 1, 0.01, a, (v) => ((a = v), draw())), slider("False alarms", 0, 0.2, 0.01, b, (v) => ((b = v), draw())));
    draw();
  },

  study(box) {
    let s = 1, h = 6, extra = 1;
    const svg = picture(box, "0 0 640 420", "The table of the country and the table of the study"), g = group(svg), says = line();
    const table = (x0, t, name) => {
      text(g, x0 + 150, 24, name, "study__title");
      ["dust", "no dust"].forEach((n, j) => text(g, x0 + 92 + 116 * j, 58, n, "study__head"));
      ["ill", "healthy"].forEach((n, i) => {
        t[i].forEach((v, j) => {
          S("rect", { x: x0 + 36 + 116 * j, y: 70 + 58 * i, width: 112, height: 54, class: i ? "study__well" : "study__ill" }, g);
          text(g, x0 + 92 + 116 * j, 104 + 58 * i, v < 1 ? "0" : many(v), "study__n");
        });
      });
    };
    const draw = () => {
      const t = X.study(X.COUNTRY, s, Math.round(10 ** (h / 2 - 1)), extra), c = X.measures(X.COUNTRY), m = X.measures(t);
      g.replaceChildren();
      table(-30, X.COUNTRY, "the country");
      table(290, t, "the study");
      text(g, 575, 104, "ill", "study__side");
      text(g, 575, 162, "healthy", "study__side");
      const few = (v) => (v < 0.001 ? `${(1e4 * v).toFixed(1)} in 10 000` : percent(v, 1));
      [["chance to be ill, with dust", few(c.withDust), few(m.withDust)], ["chance to be ill, without", few(c.without), few(m.without)], ["quotient of the chances", c.chances.toFixed(2), m.chances.toFixed(2)], ["quotient of the odds", c.odds.toFixed(2), m.odds.toFixed(2)]].forEach(([n, a, b], i) => {
        const y = 236 + 49 * i;
        S("line", { x1: 0, x2: 640, y1: y - 30, y2: y - 30, class: "study__rule" }, g);
        text(g, 0, y, n, i === 3 ? "study__what study__key" : "study__what");
        text(g, 400, y, a, i === 3 ? "study__v study__key" : "study__v");
        text(g, 636, y, b, i === 3 ? "study__v study__key" : "study__v");
      });
      says.innerHTML = extra > 1 ? `Now the study chooses by illness <b>and</b> by dust. Its quotient of the odds is ${m.odds.toFixed(2)}, twice too large, and nothing in its table shows it.` : `The study has about ${many(100 * s)} ill and ${many(t[1][0] + t[1][1])} healthy people. The quotient of the odds is <b>${m.odds.toFixed(2)}</b>, as in the country.${m.chances > 5.5 ? " With so many healthy people the quotient of the chances comes near it too." : ""}`;
    };
    box.append(says, slider("Healthy people in the study", 4, 12, 1, h, (v) => ((h = v), draw())), slider("Share of the ill", 0.2, 1, 0.1, s, (v) => ((s = v), draw())), choice([[1, "By illness only"], [2, "Patients with dust twice as often"]], extra, (v) => ((extra = v), draw())));
    draw();
  },

  curve(box) {
    const x = X.range(8).map((i) => i + 1);
    let y = x.map((v) => +(v > 4)), a = -1.2 * 3, b = 1.2, tried = false;
    const svg = picture(box, "0 0 640 280", "Eight pupils and a curve for their chances"), curve = group(svg), says = line(), px = (v) => 50 + 64 * v, py = (v) => 236 - 200 * v;
    S("line", { x1: 50, x2: 626, y1: 236, y2: 236, class: "tick__axis" }, svg);
    x.forEach((v) => text(svg, px(v), 268, v, "tick__name"));
    text(svg, 44, py(1) + 6, "yes", "tick__up");
    text(svg, 44, py(0) - 4, "no", "tick__up");
    const cells = x.map((v, i) => {
      const c = group(svg);
      S("rect", { x: px(v) - 30, y: 10, width: 60, height: 226, class: "curve__cell" }, c);
      const d = S("circle", { cx: px(v), r: 11, class: "curve__dot" }, c), l = S("line", { x1: px(v), x2: px(v), class: "curve__gap" }, c);
      press(c, "", () => ((y[i] = 1 - y[i]), (tried = false), draw()));
      return { c, d, l };
    });
    const draw = () => {
      curve.replaceChildren();
      S("path", { d: path(X.range(181).map((i) => i / 20).map((v) => [px(v), py(X.S(a + b * v))])), class: "curve__path" }, curve);
      cells.forEach(({ c, d, l }, i) => {
        d.setAttribute("cy", py(y[i]));
        d.classList.toggle("curve--yes", !!y[i]);
        l.setAttribute("y1", py(y[i]));
        l.setAttribute("y2", py(X.S(a + b * x[i])));
        c.setAttribute("aria-label", `${x[i]} hours: ${y[i] ? "passed" : "failed"}`);
      });
      const top = X.best(x, y), now = X.logChance(x, y, a, b), pc = Math.exp(now), there = top && Math.abs(X.logChance(x, y, ...top) - now) < 1e-4;
      says.innerHTML = `The chance of just these results is <b>${pc > 0.9995 ? "more than 99.9%" : pc < 0.0001 ? "less than 0.01%" : percent(pc, 2)}</b>, with the slope ${b.toFixed(2).replace("-", "−")}. ${there ? `This is the best curve. It expects <b>${X.sum(x.map((v) => X.S(a + b * v))).toFixed(1)}</b> passes, and there were ${X.sum(y)}.` : tried && !top ? "There is no best curve. Climbing never ends here." : ""}`;
    };
    const mid = slider("Middle of the curve", 0.5, 8.5, 0.1, 3, (v) => ((a = -b * v), (m = v), (tried = false), draw())), steep = slider("Slope", -4, 12, 0.1, b, (v) => ((b = v), (a = -b * m), (tried = false), draw()));
    let m = 3;
    const climb = () => {
      const top = X.best(x, y);
      tried = true;
      if (top) [a, b] = top;
      else {
        const yes = x.filter((_, i) => y[i]), no = x.filter((_, i) => !y[i]), up = !no.length || !yes.length ? 0 : Math.min(...yes) > Math.max(...no) ? 1 : -1;
        if (up) (m = up > 0 ? (Math.min(...yes) + Math.max(...no)) / 2 : (Math.max(...yes) + Math.min(...no)) / 2), (b = Math.min(1e3, Math.max(4, 2 * Math.abs(b))) * up), (a = -b * m);
        else (b = 0), (a = (no.length ? -1 : 1) * Math.min(30, Math.max(4, 2 * Math.abs(a))));
      }
      if (Math.abs(b) > 1e-6) m = -a / b;
      set(steep, b);
      set(mid, m);
      draw();
    };
    box.append(says, mid, steep, buttons([["Climb", climb], ["As at the beginning", () => ((y = x.map((v) => +(v > 4))), (b = 1.2), (m = 3), (a = -3.6), (tried = false), set(steep, b), set(mid, m), draw())]]));
    draw();
  },

  tilt(box) {
    let t = 0, seen = null;
    const svg = picture(box, "0 0 640 280", "The chances of the six faces, and the curve ln Z with its slope"), g = group(svg), says = line(), x = (v) => 470 + 78 * v, y = (z) => 250 - 17.5 * z;
    const draw = () => {
      const p = X.faces(t), m = X.mean(t);
      g.replaceChildren();
      p.forEach((v, i) => (S("rect", { x: 14 + 48 * i, y: 236 - 210 * v, width: 36, height: 210 * v, class: "tilt__bar" }, g), text(g, 32 + 48 * i, 266, i + 1, "tick__name")));
      S("line", { x1: 6, x2: 300, y1: 236, y2: 236, class: "tick__axis" }, g);
      S("path", { d: path(X.range(81).map((i) => -2 + i / 20).map((v) => [x(v), y(X.lnZ(v))])), class: "tilt__curve" }, g);
      const z = X.lnZ(t), h = 0.85;
      S("path", { d: path([[x(t - h), y(z - h * m)], [x(t + h), y(z + h * m)]]), class: "tilt__slope" }, g);
      S("circle", { cx: x(t), cy: y(z), r: 8, class: "tilt__point" }, g);
      says.innerHTML = `With β = ${t.toFixed(2).replace("-", "−")} the mean is <b>${m.toFixed(2)}</b>, and this is the slope of the curve.${seen === 6 ? " The average 6 is not reached. A larger β always comes closer to it." : seen ? ` It is the best β for the observed average ${seen}.` : ""}`;
    };
    const s = slider("The parameter β", -2, 2, 0.01, 0, (v) => ((t = v), (seen = null), draw()));
    box.append(says, s, buttons([2, 3.5, 4.5, 6].map((m) => [`Average $${m}$`, () => ((seen = m), (t = m === 6 ? 2 : X.parameter(m)), set(s, t), draw())])));
    draw();
  },

  chess(box) {
    const n = 5, names = "ABCDE", at = X.range(n).map((i) => [170 + 128 * Math.sin((2 * Math.PI * i) / n), 160 - 128 * Math.cos((2 * Math.PI * i) / n)]);
    let won;
    const start = () => (won = X.range(n).map((i) => X.range(n).map((j) => +(i < j))));
    start();
    const svg = picture(box, "0 0 640 320", "Ten games between five players, and their strengths"), arrows = group(svg), bars = group(svg), says = line();
    const games = X.range(n).flatMap((i) => X.range(i).map((j) => [j, i])).map(([i, j]) => {
      const c = group(arrows), [p, q] = [at[i], at[j]], l = Math.hypot(q[0] - p[0], q[1] - p[1]), d = [(q[0] - p[0]) / l, (q[1] - p[1]) / l], P = (s, w) => [p[0] + d[0] * s - d[1] * w, p[1] + d[1] * s + d[0] * w];
      S("path", { d: path([P(26, 0), P(l - 26, 0)]), class: "chess__wide" }, c);
      S("path", { d: path([P(24, 0), P(l - 24, 0)]), class: "chess__line" }, c);
      const head = [[P(l - 23, 0), P(l - 42, 9), P(l - 42, -9)], [P(23, 0), P(42, 9), P(42, -9)]].map((h) => S("path", { d: `${path(h)}Z`, class: "chess__head" }, c));
      press(c, "", () => (([won[i][j], won[j][i]] = [won[j][i], won[i][j]]), draw()));
      return { c, head, i, j };
    });
    at.forEach(([x, y], i) => (S("circle", { cx: x, cy: y, r: 20, class: "chess__player" }, svg), text(svg, x, y + 7, names[i], "chess__name")));
    const draw = () => {
      games.forEach(({ c, head, i, j }) => {
        head[0].style.display = won[i][j] ? "" : "none";
        head[1].style.display = won[i][j] ? "none" : "";
        c.setAttribute("aria-label", won[i][j] ? `${names[i]} beat ${names[j]}` : `${names[j]} beat ${names[i]}`);
      });
      const r = X.strengths(won), out = X.unbeaten(won), W = won.map(X.sum), low = r && Math.min(...r), top = r && Math.max(...r);
      bars.replaceChildren();
      X.range(n).forEach((i) => {
        const y = 24 + 60 * i;
        text(bars, 372, y + 24, `${names[i]}: ${W[i]} ${W[i] === 1 ? "win" : "wins"}`, "chess__wins");
        if (r) (S("rect", { x: 470, y: y + 4, width: (110 * r[i]) / top, height: 26, class: "chess__bar" }, bars), text(bars, 478 + (110 * r[i]) / top, y + 24, (r[i] / low).toFixed(1), "chess__r"));
        else text(bars, 478, y + 24, "?", "chess__r");
      });
      const list = (l) => (l.length === 1 ? names[l[0]] : `${l.slice(0, -1).map((k) => names[k]).join(", ")} and ${names[l.at(-1)]}`);
      says.innerHTML = r ? "Here are the best strengths, as multiples of the smallest one." : `There are no best strengths. <b>${list(out)}</b> ${out.length === 1 ? "has never lost" : "have never lost against the others"}.`;
    };
    box.append(says, buttons([["As at the beginning", () => (start(), draw())]]));
    draw();
  },

  faker(box) {
    let coin = true, b = X.books(), u = fresh(), last = null;
    const svg = picture(box, "0 0 420 400", "For each forecast the share of days with rain"), g = group(svg), side = el("<div></div>"), says = line(), x = (v) => 56 + 330 * v, y = (v) => 350 - 320 * v;
    const plan = () => (coin ? X.coin(b) : X.noCoin(b));
    const live = (k, weather) => {
      for (let t = 0; t < k; t++) {
        const p = plan();
        last = [X.day(b, p, weather(p, t), u), 0];
      }
      draw();
    };
    const one = (w) => {
      const p = plan();
      last = [X.day(b, p, w, u), w];
      draw(true);
    };
    const draw = (single) => {
      g.replaceChildren();
      S("line", { x1: x(0), x2: x(1), y1: y(0), y2: y(1), class: "faker__true" }, g);
      S("path", { d: path([[x(0) - 10, y(1)], [x(0) - 10, y(0) + 10], [x(1), y(0) + 10]]), class: "faker__frame" }, g);
      for (const v of [0, 0.5, 1]) (text(g, x(v), 388, percent(v), "tick__name"), text(g, 40, y(v) + 6, percent(v), "tick__up"));
      X.range(X.N + 1).forEach((i) => b.n[i] && S("circle", { cx: x(i / X.N), cy: y(b.rain[i] / b.n[i]), r: Math.max(3, 26 * Math.sqrt(b.n[i] / b.T)), class: "faker__dot" }, g));
      says.innerHTML = b.T ? `${single ? `The forecast was ${percent(last[0] / X.N)}. ` : ""}After <b>${many(b.T)}</b> ${b.T === 1 ? "day" : "days"} the promises are broken by <b>${X.miss(b).toFixed(3)}</b> on average.` : "No day has passed yet. Each dot will be a forecast, and it should come to lie on the line.";
    };
    side.append(says, choice([[true, "With a secret coin"], [false, "Without a coin"]], coin, (v) => ((coin = v), (b = X.books()), draw())), buttons([["Rain", () => one(1)], ["No rain", () => one(0)]]), buttons([["$1000$ days of spite", () => live(1000, X.spite)], ["$1000$ days, rain on every second", () => live(1000, (_, t) => t % 2)], ["$1000$ days, a rainy month and a dry one in turn", () => live(1000, (_, t) => +(Math.floor(t / 30) % 2 === 0))], ["Begin again", () => ((b = X.books()), draw())]]));
    box.append(side);
    draw();
  },
};
