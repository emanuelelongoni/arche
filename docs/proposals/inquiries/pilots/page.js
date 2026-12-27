// Turns the text of a pilot into chapters: Markdown with a few blocks of its own.
import { inline, md as plain, el, store } from "./kit.js";

/** A list may follow a line of text without an empty line between. */
export const md = (s) => {
  const out = [];
  for (const line of s.trim().split("\n")) {
    const before = out[out.length - 1] ?? "";
    if (/^(- |1\. )/.test(line) && before && !/^- /.test(before)) out.push("");
    out.push(line);
  }
  return plain(out.join("\n"));
};

/** Round quotation marks outside formulas, and a stop after a formula goes into it, so that no line begins with it. */
const set = (text) =>
  text
    .split(/(\$\$[\s\S]*?\$\$|\$[^$]*\$)/)
    .map((t, i) => (i % 2 ? t : t.replace(/(^|[\s(])"/g, "$1“").replace(/"/g, "”").replace(/'/g, "’")))
    .join("")
    .replace(/(\$\$[\s\S]*?\$\$)|\$([^$]+)\$([.,;:?])/g, (all, block, t, stop) => (block ? all : `$${t}\\mathord{${stop}}$`));

export function parse(source) {
  const text = set(source);
  const [head, ...chapters] = text.split(/^# /m);
  const meta = Object.fromEntries([...head.matchAll(/^(\w+): (.*)$/gm)].map(([, k, v]) => [k, v]));
  return {
    ...meta,
    chapters: chapters.map((c) => {
      const [title, ask, ...rest] = c.split("\n");
      return { title, ask: ask.replace(/^@ /, ""), body: rest.join("\n") };
    }),
  };
}

/** The blocks of a chapter, in order: { kind, arg, parts } or { kind: "text", text }. */
export function blocks(body) {
  const all = [];
  let text = [];
  let open = null;
  const flush = () => {
    if (text.join("").trim()) all.push({ kind: "text", text: text.join("\n") });
    text = [];
  };
  for (const line of body.split("\n")) {
    const start = line.match(/^:::(\w+) ?(.*)$/);
    if (start) {
      flush();
      open = { kind: start[1], arg: start[2], parts: [{ label: "", text: "" }] };
    } else if (line === ":::") {
      all.push(open);
      open = null;
    } else if (open && line.startsWith("+++ ")) open.parts.push({ label: line.slice(4), text: "" });
    else if (open) open.parts[open.parts.length - 1].text += `${line}\n`;
    else if (line.startsWith("## ")) {
      flush();
      all.push({ kind: "h2", text: line.slice(3) });
    } else text.push(line);
  }
  flush();
  return all;
}

/** A field that keeps what is written in it. */
function field(key, label, rows) {
  const box = el(`<label class="field"><span>${label}</span><textarea rows="${rows}"></textarea></label>`);
  const area = box.querySelector("textarea");
  area.value = store.get(key, "");
  const grow = () => {
    area.style.height = "auto";
    if (area.scrollHeight) area.style.height = `${area.scrollHeight + 2}px`;
  };
  area.addEventListener("input", () => {
    store.set(key, area.value);
    grow();
  });
  requestAnimationFrame(grow);
  return box;
}

/** A task: the reader writes, and opens one hint after the other, and ours at the end. */
function task(pilot, { arg, parts }) {
  const [ask, ...more] = parts;
  const box = el(`<section class="task"><div class="task__ask">${md(ask.text)}</div></section>`);
  box.append(field(`pilot:${pilot}:${arg}`, "Your notes", 2));
  const shown = el('<div class="task__more"></div>');
  const row = el('<div class="buttons"></div>');
  let n = 0;
  const draw = () => {
    row.replaceChildren();
    const add = (i, text) => {
      const b = el(`<button type="button">${text}</button>`);
      b.addEventListener("click", () => {
        const fresh = more.slice(n, i + 1);
        n = i + 1;
        for (const p of fresh) shown.append(el(`<div class="${p.label === "Ours" ? "ours" : "hint"}" tabindex="-1"><h3>${p.label === "Ours" ? "Our answer" : p.label}</h3>${md(p.text)}</div>`));
        draw();
        shown.lastElementChild.focus({ preventScroll: true });
      });
      row.append(b);
    };
    if (n >= more.length) return;
    if (n < more.length - 1) add(n, more[n].label);
    add(more.length - 1, "Our answer");
  };
  draw();
  box.append(row, shown);
  return box;
}

const when = ["At the beginning", "Then", "Later", "At the end"];
/** The question of the inquiry, asked again. What was written before stands beside it. */
function answer(pilot, { arg, parts }) {
  const stage = +arg;
  const box = el(`<section class="answer"><div class="answer__ask">${md(parts[0].text)}</div></section>`);
  const old = [];
  for (let i = 0; i < stage; i++) {
    const v = store.get(`pilot:${pilot}:answer${i}`, "");
    if (v.trim()) old.push([when[i], v]);
  }
  if (old.length) {
    const list = el('<div class="answer__old"><h3>What you wrote before</h3></div>');
    for (const [t, v] of old) {
      const p = el(`<p><b>${t}.</b> <span></span></p>`);
      p.querySelector("span").textContent = v;
      list.append(p);
    }
    box.append(list);
  }
  box.append(field(`pilot:${pilot}:answer${stage}`, "Your answer now", 3));
  return box;
}

const make = {
  text: (_, b) => el(`<div class="text">${md(b.text)}</div>`),
  h2: (_, b) => el(`<h2>${inline(b.text)}</h2>`),
  law: (_, b) => el(`<section class="law"><h3>${inline(b.arg)}</h3>${md(b.parts[0].text)}</section>`),
  read: (_, b) => {
    const [to, name] = b.arg.split(" | ");
    return el(`<aside class="read"><span>A reading</span><h3>${inline(`[${name}](${to})`)}</h3>${md(b.parts[0].text)}</aside>`);
  },
  try: task,
  answer,
  ours: (_, b) => {
    const box = el(`<section class="task"><div class="buttons"><button type="button">Compare with our answer</button></div><div class="ours" hidden>${md(b.parts[0].text)}</div></section>`);
    const button = box.querySelector("button");
    button.addEventListener("click", () => {
      box.querySelector(".ours").hidden = false;
      button.remove();
    });
    return box;
  },
  found: (_, b) => el(`<section class="found"><h2>What you have in hand</h2>${md(b.parts[0].text)}</section>`),
};

export function chapter(pilot, body, pieces) {
  const box = el('<div class="body"></div>');
  for (const b of blocks(body)) {
    if (b.kind === "piece") {
      const p = el(`<figure class="piece piece--${b.arg}"></figure>`);
      box.append(p);
      pieces[b.arg](p);
    } else box.append(make[b.kind](pilot, b));
  }
  return box;
}
