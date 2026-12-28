// Newsreader, which nearly everything is set in, comes in small cuts (scripts/fonts.py). Every page asks for the upright
// letters before the browser has read the style sheets. Only for these: on a slow line each further file asked for ahead
// takes its share from the style sheets, and the page appears later (measured: README.md, "How fast it is").
import { preload } from "react-dom";
import file from "../app/fonts/first.json";

export const first = () => preload(file.text, { as: "font", type: "font/woff2", crossOrigin: "anonymous" });
