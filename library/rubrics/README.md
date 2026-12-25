# Rubrics

What the AI that reviews written answers is told about an exercise, besides the question and the good answer that the library has already. How it is used is in [web/README.md](../../web/README.md), "Reviews"; how it is measured is in [docs/proposals/ai-review](../../docs/proposals/ai-review/README.md).

Each file holds exercises by their id: that of a problem, or that of a page or reading, `/`, and the name of its `:::write`. The names of the files mean nothing. For each exercise:

- `must`: what any correct answer has to establish, by whatever route. Never the steps of the library's own proof.
- `may_use`: what may be cited without proof at this point.
- `mistakes`: wrong turns that are likely here.

An exercise without a rubric can still be reviewed, from its question and its good answer. `python3 docs/proposals/ai-review/check.py` checks the form.

Readers can find these files, since the repository is public. The site does not show them.
