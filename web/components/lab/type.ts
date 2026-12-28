import { Archivo, IBM_Plex_Mono } from "next/font/google";

// The letters of the lab. Fetched only by a page that has a bench.
const text = Archivo({ subsets: ["latin"], variable: "--lab-text", preload: false });
const label = IBM_Plex_Mono({ subsets: ["latin"], weight: "400", variable: "--lab-label", preload: false });
export const LETTERS = `${text.variable} ${label.variable}`;
