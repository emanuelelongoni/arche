import type { Metadata, Viewport } from "next";
import { JetBrains_Mono, Newsreader } from "next/font/google";
import type { ReactNode } from "react";
import "../../design/tokens.css";
import "../../design/base.css";
import "katex/dist/katex.min.css";
import "./globals.css";
import "./reading.css";
import "./study.css";
import { Study } from "../components/study/Study";
import { SEARCH_ENGINES_MAY_LIST } from "../lib/site";

const newsreader = Newsreader({ subsets: ["latin", "latin-ext"], style: ["normal", "italic"], axes: ["opsz"], variable: "--loaded-serif" });
const mono = JetBrains_Mono({ subsets: ["latin", "latin-ext"], variable: "--loaded-mono" });

export const metadata: Metadata = {
  title: { default: "Archē", template: "%s · Archē" },
  description: "An open mathematical library for long-term study.",
  ...(SEARCH_ENGINES_MAY_LIST ? {} : { robots: { index: false } }),
};
export const viewport: Viewport = { themeColor: "#FAFCF7" };

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html lang="en-GB" className={`${newsreader.variable} ${mono.variable}`}>
      <body>
        {children}
        <Study />
      </body>
    </html>
  );
}
