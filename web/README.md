# web

The reader of Archē, first version: a plant one zooms into, with the inquiries as canopies, the developments as fronds and the atoms as leaves, and a page for each development, atom and inquiry. What it looks like and why is in [DESIGN.md](DESIGN.md).

With Git and Node 24 or later, from nothing:

```sh
git clone --branch claude/web-reader https://github.com/emanuelelongoni/arche.git
cd arche/web
npm install
npm run build && npm start
```

Then open <http://localhost:3000>; Ctrl-C stops it. Once the pull request is merged, leave out `--branch claude/web-reader`. If port 3000 is taken, end with `npm start -- -p 3001` instead.

`npm run dev` does the same with reloading while you change the code; pages are slower to open.

## Where the content comes from

Nothing is copied. The server reads the repository above `web/` (or the one named by `ARCHE_ROOT`):

| Read | By | When |
|---|---|---|
| `library/developments/*.md` and their sidecars | `lib/developments.ts` | once, then kept |
| `library/atoms/**/*.yaml` | `lib/repo.ts` | an atom when a page first needs it; what points at what, when the server starts |
| The inquiry maps, `docs/vision/level-2-map.md` and `docs/vision/maps/*.md` | `lib/inquiries.ts` | once, then kept |
| `design/*.css` | `app/globals.css` | at build |

The plant, the developments and the inquiries are made at build; atom pages are made when asked for. **After the content changes, build and start again.** A field the reader does not know is ignored; an atom or check that is missing leaves a line saying so.

`data/inquiries.json` is transcribed by hand from the maps: which handle is which development, how the inquiries depend on each other, and the short question under each title. The questions of three inquiries (uniform fibres, coset actions, complements) are shortenings written for this page, and that of quotients is the first part of its map's question. `npm run check:inquiries` compares the file with the maps and the developments, and fails when they disagree; run it after a map or a development is added. A development that no map places has a page but no frond.

## Checks

```sh
npx tsc --noEmit
npm run check:inquiries
npm start -- -p 3210 &          # after a build
npm run check:pages -- http://localhost:3210
```

`check:pages` asks the server for every development and inquiry and for about 600 atoms from all clusters, and looks for errors of status, of KaTeX, and for directives or links left unresolved. It looks at structure only, not at the mathematics. The marking of answers follows `tools/render_development.py`.

## Not here

Accounts, progress, search, comments, analytics, dark mode, deployment. The root `vercel.json` still turns off automatic Git deployments. To deploy to Vercel, the project's Root Directory must be `web`, and the server needs `library/` at run time, which has not been set up.
