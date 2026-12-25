# Paths that follow an idea

`ideas.yaml` holds paths that follow one idea through several subjects. A reader can choose one as a goal at `/next/path`. The site adds what this reader still needs before each station and counts what they have as behind them, so the file says only what the path is about.

A path has

- `title`, `question` and `about`: what the reader sees when choosing. `about` must make sense without the question.
- `for`: what it has to do with what the reader knows from elsewhere, one or two sentences for each of the `backgrounds` that really fits. Leave the others out.
- `stations`, five or six: a `title`, the readings it is about as `inquiry/reading`, and `why`, one sentence on what the station gives to the idea.

Rules

- Every reading has questions in `library/placement`. `tools/placement.py` checks this.
- No reading of a station is needed by a station before it; otherwise the reader has it already when they come there. The unit tests check this.
- `why` says what happens at the station, and claims nothing that the reading does not prove.
- A path ends where the idea is said in full, or where it surprises.

Goals that need no file: every inquiry with questions, every subject, every single reading. For those the reasons come from `needs` in the designs. How a path is made of all this: `docs/proposals/next/paths.md`.
