# Archē design system (imported)

A starting point for Archē's visual language, imported from the Algebra B study app (`apps/arche-app` there, where it was called Stoichea, "air + canopy": light, futuristic, in harmony with nature). The reader in `web/` uses it, as [web/DESIGN.md](../web/DESIGN.md) describes, and it will be adapted.

## What is here

| Path | What it is |
|---|---|
| `tokens.css` | Custom properties: surfaces (`--air*`), ink, greens, subject keys (`--k-*`), rules, mastery and outcome colours, glass, type scale, geometry, spacing, motion. |
| `lights.css` | The four lights of the day: other values for the same tokens in the morning, in the evening and at night. How they are used is in [web/DESIGN.md](../web/DESIGN.md#four-lights). |
| `base.css` | Document defaults, type utilities (`.t-eyebrow`, `.t-h1`…), `.pane`, `.btn`, `.pill`, `.chip-ok/-miss`, `.input`, `.contour-bg`, `.md-body` tables. Needs `tokens.css` first. |
| `demo.html` | Static specimen of the above. Open it in a browser. |
| `brand/` | The mark in its versions, the name with it (`wordmark.svg`), and `make.mjs`, which draws the mark. Drawn for Archē on 25 December 2026. What they mean is in [web/DESIGN.md](../web/DESIGN.md#the-mark). |
| `reference/react/` | The Next.js components that used these classes (`Pane`, `Button`, `Pill`, `PageHeader`, `ProgressCircle`, `AppShell`, subject keys). Copied unchanged for reference; they import `next/link` and are not built here. |

## Changes from the source

- Fonts: the source wired Newsreader and JetBrains Mono through `next/font`. Here `--font-display`, `--font-body` and `--font-mono` name them directly with serif and monospace fallbacks. Nothing is bundled, so load the fonts yourself or accept the fallbacks.
- Dropped the legacy aliases (`--fg`, `--muted`, `--border`, `--accent`, `--bg`, `--card-bg`), which only served old inline styles.
- Left behind the knowledge-graph page styles (`.graph-page`, `.hdr`, `.tree-page`, about 600 lines): they belong to the frozen graph app, not to the design system.
- The KaTeX import was removed; add it where a page needs maths.

## To adapt first

- Subject keys are the Algebra B subjects (mathematics, physics…); Archē may want its own set.
- The mastery colours and the "Today" link in `AppShell` come from the study app and may not apply to a library.
