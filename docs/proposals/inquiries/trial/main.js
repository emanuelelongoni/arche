import { home } from "./home.js";
import { mirrors } from "./mirrors.js";
import { sentence } from "./sentence.js";
import { cabinet } from "./cabinet.js";
import { cases } from "./cases.js";

const PAGES = { home, mirrors, sentence, cabinet, cases };
const NAMES = { mirrors: "The sheet", sentence: "The sentence", cabinet: "The cabinet", cases: "The table" };
let stop = null;
const show = () => {
  const name = PAGES[location.hash.slice(1)] ? location.hash.slice(1) : "home";
  stop?.();
  document.body.dataset.q = name;
  const page = document.getElementById("page");
  page.replaceChildren();
  document.getElementById("tabs").innerHTML = Object.entries(NAMES).map(([k, n]) => `<a href="#${k}"${k === name ? ' aria-current="page"' : ""}>${n}</a>`).join("");
  scrollTo(0, 0);
  stop = PAGES[name](page) ?? null;
};
addEventListener("hashchange", show);
show();
