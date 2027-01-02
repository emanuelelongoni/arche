import { home } from "./home.js";
import { carry } from "./carry.js";
import { lab } from "./lab.js";
import { word } from "./word.js";
import { thread } from "./thread.js";
import { chain } from "./chain.js";

const PAGES = { home, carry, lab, word, thread, chain };
const NAMES = { carry: "Carry", lab: "Laboratory", word: "Missing word", thread: "Common thread", chain: "Chain" };
const show = () => {
  const name = PAGES[location.hash.slice(1)] ? location.hash.slice(1) : "home";
  document.body.dataset.q = name;
  const page = document.getElementById("page");
  page.replaceChildren();
  document.getElementById("tabs").innerHTML = Object.entries(NAMES).map(([k, n]) => `<a href="#${k}"${k === name ? ' aria-current="page"' : ""}>${n}</a>`).join("");
  scrollTo(0, 0);
  PAGES[name](page);
};
addEventListener("hashchange", show);
show();
