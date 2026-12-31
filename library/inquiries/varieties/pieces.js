// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group, focused } from "../draw.js";
import * as X from "./math.js";

const say = (node, text) => (node.innerHTML = inline(text));
const any = (n) => Math.floor(Math.random() * n);
const lamps = (row, more = "") => `<span class="lamps">${row.map((x, i) => `<i class="${x ? "lit" : ""} ${more.includes(i) ? "seen" : ""}"></i>`).join("")}</span>`;
const letters = (n) => `<span class="lamps letters">${X.range(n).map((i) => `<b>${X.names[i]}</b>`).join("")}</span>`;
const toggle = (text, on, act) => {
  const b = el(`<button type="button" class="flip" aria-pressed="${!!on}">${inline(text)}</button>`);
  b.addEventListener("click", () => act(b));
  return b;
};
const shown = (b, on) => b.setAttribute("aria-pressed", !!on);

export const pieces = {
  mix(box) {
    let k = 0, rows, burn = [0, 0, 0, 0], won = false;
    const table = el('<div class="rows"></div>'), cards = el('<ul class="cards"></ul>'), says = line(), rule = el('<div class="flips"></div>');
    const draw = () => {
      const b = X.boxes[k], made = X.count(burn, rows), fine = b.cards.map((c) => X.content(c, made)), all = fine.every(Boolean);
      table.innerHTML = `<div><span></span>${letters(6)}</div>${rows.map((r, i) => `<div><span>Solution ${i + 1}</span>${lamps(r)}</div>`).join("")}<div class="made"><span>New row</span>${lamps(made)}</div>`;
      cards.innerHTML = b.cards.map((c, i) => `<li class="${fine[i] ? "" : "bad"}">${inline(X.words(c))}</li>`).join("");
      if (all) won = true;
      say(says, all ? `All cards are content with the new row.${rows.some((r) => r.join() === made.join()) ? " But it is one of the three old ones." : ""} Does your rule also work if you draw three solutions again?` : `${fine.filter((x) => !x).length === 1 ? "One card is" : `${fine.filter((x) => !x).length} cards are`} not content with the new row.`);
    };
    const load = (i) => {
      k = i;
      rows = X.boxes[k].show.map(X.row);
      draw();
    };
    ["none", "one", "two", "three"].forEach((t, i) => rule.append(toggle(t, 0, (b) => {
      burn[i] = 1 - burn[i];
      shown(b, burn[i]);
      draw();
    })));
    rule.prepend(el("<span>The new lamp burns if it burns in</span>"));
    const body = el('<div class="two"></div>');
    body.append(table, cards);
    box.append(choice(X.boxes.map((b, i) => [i, b.name]), 0, load), rule, says, body, buttons([["Draw three solutions again", () => {
      rows = X.three(X.boxes[k].cards, 6, any);
      draw();
    }]]));
    load(0);
  },

  force(box) {
    const n = 8;
    let cards, on;
    const row = el('<div class="flips big"></div>'), says = line(), pile = el('<ul class="cards"></ul>');
    const keys = X.range(n).map((i) => toggle(`$${X.names[i]}$`, 0, () => {
      if (on[i]) return;
      on[i] = 1;
      draw();
    }));
    row.append(...keys);
    const draw = () => {
      keys.forEach((b, i) => shown(b, on[i]));
      pile.innerHTML = cards.map((c) => `<li class="${X.happy(c, on) ? "" : "bad"}">${inline(X.cardWords(c))}</li>`).join("");
      say(says, X.forceWords(cards, on));
    };
    const again = () => {
      on = Array(n).fill(0);
      draw();
    };
    const load = () => {
      cards = X.conclude(n, any);
      again();
    };
    box.append(row, says, pile, buttons([["All off again", again], ["Another pile", load]]));
    load();
  },

  regret(box) {
    let k = 0, t, full = false;
    const wishes = el('<ul class="cards"></ul>'), says = line(), grid = el('<div class="day"></div>'), cells = [];
    grid.append(el("<span></span>"), ...X.hours.map((h) => el(`<small>${h}</small>`)));
    X.people.forEach((p, j) => {
      grid.append(el(`<span>${p}</span>`));
      cells.push(X.hours.map((h) => {
        const b = el('<button type="button"></button>');
        b.addEventListener("click", () => {
          if (t[j] === h) t[j] = null;
          else if (X.allowed(now(), t, j, h)) t[j] = h;
          else return say(says, `${p} cannot have $${h}$ o'clock, because of what is already fixed${full ? " or follows" : ""}.`);
          draw();
        });
        grid.append(b);
        return b;
      }));
    });
    const now = () => (full ? X.shortest(X.bounds(X.days[k])) : X.bounds(X.days[k]));
    const draw = () => {
      const d = now();
      cells.forEach((l, j) => l.forEach((b, i) => {
        const h = X.hours[i], mine = t[j] === h, ok = mine || X.allowed(d, t, j, h);
        b.className = mine ? "mine" : ok ? "" : "no";
        b.setAttribute("aria-label", `${X.people[j]} ${h} o'clock${mine ? ", chosen" : ok ? "" : ", not possible"}`);
      }));
      say(says, X.dayWords(d, t));
    };
    const clear = () => {
      t = X.people.map(() => null);
      draw();
    };
    const load = () => {
      wishes.innerHTML = X.days[k].map((w) => `<li>${inline(X.wishWords(w))}</li>`).join("");
      clear();
    };
    box.append(wishes, choice([[false, "Only the wishes"], [true, "All conclusions about two people"]], false, (v) => {
      full = v;
      clear();
    }), says, grid, buttons([["Begin again", clear], ["Another Saturday", () => {
      k = (k + 1) % X.days.length;
      load();
    }]]));
    load();
  },

  secret(box) {
    let all, first, yes, no, now, n;
    const row = el('<div class="flips big"></div>'), says = line(), known = el('<div class="known"></div>');
    const keys = X.range(6).map((i) => toggle(`$${X.names[i]}$`, 0, (b) => {
      now ^= 32 >> i;
      shown(b, now & (32 >> i));
    }));
    row.append(...keys);
    const set = (l) => l.map((x) => `<span>${lamps(X.bits(6, x))}</span>`).join("");
    const draw = () => {
      const l = X.spread(yes);
      known.innerHTML = `<p>Solutions, as far as we know: ${l.length} of ${all.length}</p><div>${set(l)}</div>`;
      return l;
    };
    const load = () => {
      all = X.secret(any);
      first = all[any(8)];
      yes = [first];
      no = [];
      n = 0;
      now = 0;
      keys.forEach((b) => shown(b, 0));
      draw();
      say(says, "There are $8$ solutions. One of them is given. Set a row, and ask whether it is a solution.");
    };
    const ask = () => {
      const l = X.spread(yes);
      if (l.length === 8) return say(says, `You know all $8$ solutions already. It took ${n} questions.`);
      if (l.includes(now)) return say(says, "That is a solution, but we knew it already.");
      if (no.some((x) => l.some((y) => (x ^ y ^ l[0]) === now))) return say(says, "That is no solution. It follows from a row that was none, by mixing it with two solutions.");
      n++;
      if (!all.includes(now)) {
        no.push(now);
        return say(says, `No, that is no solution. Questions so far: $${n}$.`);
      }
      yes.push(now);
      const m = draw();
      say(says, m.length === 8 ? `Yes, and now you know all $8$ solutions, after $${n}$ ${n === 1 ? "question" : "questions"}.` : `Yes. By mixing we now know $${m.length}$ solutions. Questions so far: $${n}$.`);
    };
    box.append(row, buttons([["Is this a solution?", ask], ["A new secret", load]]), says, known);
    load();
  },

  rules(box) {
    const f = [0, 0, 0, 0, 0, 0, 0, 0], kinds = ["imp", "or", "dif", "even", "one", "nae"];
    let kind = "imp";
    const svg = picture(box, "0 0 400 330", "The eight lamps of a rule with three places, at the corners of a cube"), right = el("<div></div>"), says = line(), proof = el('<div class="rows proof"></div>');
    svg.removeAttribute("role");
    const at = (x) => {
      const [a, b, c] = X.bits(3, x);
      return [60 + 190 * c + 90 * a, 280 - 170 * b - 60 * a];
    };
    for (const x of X.range(8)) for (const b of [1, 2, 4]) if (!(x & b)) {
      const [p, q] = at(x), [r, s] = at(x | b);
      S("path", { d: `M${p} ${q}L${r} ${s}`, class: "edge" }, svg);
    }
    const nodes = X.range(8).map((x) => {
      const g = group(svg), [p, q] = at(x);
      S("circle", { cx: p, cy: q, r: 27, class: "bulb" }, g);
      S("text", { x: p, y: q + 6, class: "mark" }, g).textContent = X.bits(3, x).join("");
      press(g, "", () => {
        f[x] = 1 - f[x];
        draw();
      });
      return g;
    });
    const draw = () => {
      nodes.forEach((g, x) => {
        g.firstChild.setAttribute("class", f[x] ? "bulb lit" : "bulb");
        g.setAttribute("aria-label", `From ${X.bits(3, x).join(" ")} the rule makes ${f[x]}`);
      });
      const bad = X.broken(f, kind), card = X.kinds[kind].words(["a", "b", "c"]), n = X.kinds[kind].n;
      if (bad) {
        const made = X.apply(f, bad);
        say(says, "Your rule does not keep the card. These three rows please it, and the row under the line does not:");
        proof.innerHTML = `<div>${letters(n)}</div>${bad.map((r) => `<div>${lamps(r)}</div>`).join("")}<div class="made">${lamps(made)}</div>`;
      } else {
        say(says, `Your rule keeps the card. Of the $256$ rules with three places $${X.howMany([kind])}$ do.`);
        proof.innerHTML = "";
      }
      right.dataset.card = card;
    };
    right.append(choice(kinds.map((k) => [k, X.kinds[k].words(["a", "b", "c"])]), kind, (k) => {
      kind = k;
      draw();
    }), says, proof);
    box.append(right);
    draw();
  },

  election(box) {
    const votes = [[0, 1, 2], [0, 1, 2], [1, 0, 2]], says = line(), booths = el('<div class="booths"></div>'), table = el('<div class="asked"></div>');
    const draw = () => {
      const had = focused(box)?.dataset?.who;
      booths.replaceChildren(...votes.map((o, v) => {
        const b = el(`<div><p>Voter ${v + 1}</p></div>`);
        o.forEach((c, i) => {
          const k = el(`<button type="button" class="c${c}" data-who="${v}${c}" aria-label="Voter ${v + 1}: ${X.cand[c]} stands at place ${i + 1}">${i + 1}. ${X.cand[c]}</button>`);
          k.addEventListener("click", () => {
            if (i) [o[i], o[i - 1]] = [o[i - 1], o[i]];
            else o.push(o.shift());
            draw();
          });
          b.append(k);
        });
        return b;
      }));
      if (had) booths.querySelector(`[data-who="${had}"]`)?.focus();
      const rows = votes.map(X.answers), all = X.majority(rows), yes = (x) => (x ? "yes" : "no");
      table.innerHTML = `<b></b><b>1</b><b>2</b><b>3</b><b>Country</b>${["Ada before Ben?", "Ben before Cleo?", "Cleo before Ada?"].map((q, i) => `<span>${q}</span>${rows.map((r) => `<span class="${yes(r[i])}">${yes(r[i])}</span>`).join("")}<span class="all ${yes(all[i])}">${yes(all[i])}</span>`).join("")}`;
      say(says, X.countryWords(all));
    };
    box.append(booths, says, table);
    draw();
  },

  sort(box) {
    const list = Object.keys(X.kinds), inside = new Set(["even"]), rules = el('<div class="six"></div>'), shelf = el('<div class="flips shelf"></div>'), says = line();
    const draw = () => {
      const b = [...inside];
      rules.innerHTML = X.good.map(([name, f]) => {
        const bad = b.find((k) => X.broken(f, k));
        return `<div class="${bad ? "out" : "lit"}">${inline(name)}<small>${bad ? "out" : "keeps the box"}</small></div>`;
      }).join("");
      say(says, X.verdict(b));
    };
    for (const k of list) shelf.append(toggle(X.kinds[k].words(["a", "b", "c"]), inside.has(k), (b) => {
      if (!inside.delete(k)) inside.add(k);
      shown(b, inside.has(k));
      draw();
    }));
    box.append(rules, says, shelf);
    draw();
  },

  winner(box) {
    const sign = ["R", "P", "S"], says = line(), rows = el('<div class="hands"></div>'), goal = el('<div class="hands goal"></div>');
    let task, l, one, n;
    const html = (r) => r.map((x) => `<b class="h${x}">${sign[x]}</b>`).join("");
    const draw = () => {
      goal.innerHTML = `<span>Wanted</span><div>${html(task.goal)}</div>`;
      rows.replaceChildren(...l.map((r, i) => {
        const b = el(`<button type="button" data-row="${i}" aria-pressed="${i === one}" aria-label="Row ${i + 1}: ${r.map((x) => sign[x]).join(" ")}">${html(r)}</button>`);
        b.addEventListener("click", () => pick(i));
        return b;
      }));
    };
    const pick = (i) => {
      if (one === null) {
        one = i;
        say(says, "And with which row is it to be mixed?");
      } else if (one === i) {
        one = null;
        say(says, "Choose two rows.");
      } else {
        const r = X.mixRows(l[one], l[i]), old = l.findIndex((x) => x.join() === r.join());
        one = null;
        if (old >= 0) say(says, "That makes a row that you have already.");
        else if (l.length === 9) say(says, "There is no more room. Begin again.");
        else {
          l.push(r);
          n++;
          say(says, r.join() === task.goal.join() ? `There it is, after $${n}$ new rows.${n > 3 ? " It can be done with $3$." : " Fewer are not enough."}` : `New rows so far: $${n}$. Not yet the row that is wanted.`);
        }
      }
      draw();
      rows.querySelector(`[data-row="${i}"]`)?.focus();
    };
    const again = () => {
      l = task.rows.map((r) => [...r]);
      one = null;
      n = 0;
      draw();
      say(says, "Choose two rows.");
    };
    const load = () => {
      task = X.wanted(any);
      again();
    };
    box.append(goal, says, rows, buttons([["Begin again", again], ["Another task", load]]));
    load();
  },
};
