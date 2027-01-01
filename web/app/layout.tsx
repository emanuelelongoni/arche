import type { Metadata } from "next";
import { Caveat, JetBrains_Mono } from "next/font/google";
import localFont from "next/font/local";
import type { ReactNode } from "react";
import "../../design/tokens.css";
import "../../design/base.css";
import "katex/dist/katex.min.css";
import "./fonts/newsreader.css";
import "./globals.css";
import "./reading.css";
import "./study.css";
import "./hands.css";
import "./goto.css";
import "./viewbar.css";
import "../../design/lights.css";
import { LIGHT_SCRIPT } from "../lib/light";
import { first } from "../lib/letters";
import { Ahead } from "../components/Ahead";
import Counted from "../components/Counted";
import { Editorial } from "../components/editorial/Editorial";
import { Foot } from "../components/foot/Foot";
import { Keeper } from "../components/offline/Keeper";
import { OtherStep } from "../components/study/ReadingBar";
import { Study } from "../components/study/Study";
import { SEARCH_ENGINES_MAY_LIST } from "../lib/site";

// Code. Fetched only where there is some.
const mono = JetBrains_Mono({ subsets: ["latin"], variable: "--loaded-mono", preload: false });
// The red pen of a review. Fetched only where there is one.
const hand = Caveat({ subsets: ["latin", "latin-ext"], variable: "--loaded-hand", preload: false });
// The ē of Newsreader alone, for days that are set in a letter without one.
const macron = localFont({
  src: [
    { path: "./fonts/e-macron-upright.woff2", weight: "200 800", style: "normal" },
    { path: "./fonts/e-macron-italic.woff2", weight: "200 800", style: "italic" },
  ],
  variable: "--loaded-macron",
  adjustFontFallback: false,
  preload: false,
  declarations: [{ prop: "unicode-range", value: "U+0113" }],
});

export const metadata: Metadata = {
  title: { default: "Archē", template: "%s · Archē" },
  description: "An open mathematical library for long-term study.",
  ...(SEARCH_ENGINES_MAY_LIST ? {} : { robots: { index: false } }),
};

export default function RootLayout({ children }: { children: ReactNode }) {
  first();
  return (
    <html lang="en-GB" suppressHydrationWarning className={`${macron.variable} ${mono.variable} ${hand.variable}`}>
      <head>
        <script dangerouslySetInnerHTML={{ __html: LIGHT_SCRIPT }} />
      </head>
      <body>
        {children}
        <OtherStep />
        <Foot />
        <Study />
        <Editorial />
        <Ahead />
        <Counted />
        <Keeper />
      </body>
    </html>
  );
}
