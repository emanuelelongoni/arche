import type { MetadataRoute } from "next";

/** Lets the site be put on a home screen or in a dock, and open there in a window of its own. */
export default function manifest(): MetadataRoute.Manifest {
  return {
    id: "/",
    name: "Archē",
    short_name: "Archē",
    description: "An open mathematical library for long-term study.",
    lang: "en-GB",
    start_url: "/",
    display: "standalone",
    background_color: "#FAFCF7",
    theme_color: "#FAFCF7",
    categories: ["education"],
    icons: [
      { src: "/app/192.png", sizes: "192x192", type: "image/png" },
      { src: "/app/512.png", sizes: "512x512", type: "image/png" },
      // The same tile: what stands in it keeps to the middle, so it may be cut to any shape.
      { src: "/app/512.png", sizes: "512x512", type: "image/png", purpose: "maskable" },
    ],
    shortcuts: [
      { name: "Desk", url: "/desk" },
      { name: "What next?", url: "/next" },
      { name: "Library", url: "/library" },
    ],
  };
}
