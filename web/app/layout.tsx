import type { Metadata, Viewport } from "next";
import { Caveat, JetBrains_Mono, Newsreader } from "next/font/google";
import localFont from "next/font/local";
import type { ReactNode } from "react";
import "../../design/tokens.css";
import "../../design/base.css";
import "katex/dist/katex.min.css";
import "./globals.css";
import "./reading.css";
import "./study.css";
import "./hands.css";
import "./days.css";
import Counted from "../components/Counted";
import { Foot } from "../components/foot/Foot";
import { Keeper } from "../components/offline/Keeper";
import { Study } from "../components/study/Study";
import { SEARCH_ENGINES_MAY_LIST } from "../lib/site";

// Only the files of `subsets` are fetched ahead; the browser gets those of other alphabets when a page needs them.
const newsreader = Newsreader({ subsets: ["latin"], style: ["normal", "italic"], axes: ["opsz"], variable: "--loaded-serif" });
const mono = JetBrains_Mono({ subsets: ["latin"], variable: "--loaded-mono" });
// The red pen of a review. Fetched only where there is one.
const hand = Caveat({ subsets: ["latin", "latin-ext"], variable: "--loaded-hand", preload: false });
// Every page says Archē, and Newsreader keeps its ē in two files of 90 KB. These hold that one letter of it.
const macron = localFont({
  src: [
    { path: "./fonts/e-macron-upright.woff2", weight: "200 800", style: "normal" },
    { path: "./fonts/e-macron-italic.woff2", weight: "200 800", style: "italic" },
  ],
  variable: "--loaded-macron",
  adjustFontFallback: false,
  declarations: [{ prop: "unicode-range", value: "U+0113" }],
});

export const metadata: Metadata = {
  title: { default: "Archē", template: "%s · Archē" },
  description: "An open mathematical library for long-term study.",
  ...(SEARCH_ENGINES_MAY_LIST ? {} : { robots: { index: false } }),
};
export const viewport: Viewport = { themeColor: "#FAFCF7" };

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html lang="en-GB" className={`${macron.variable} ${newsreader.variable} ${mono.variable} ${hand.variable}`}>
      <body>
        {children}
        <Foot />
        <Study />
        <Counted />
        <Keeper />
      </body>
    </html>
  );
}
