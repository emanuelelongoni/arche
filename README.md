# Archē

Archē is an open mathematical library for long-term study. [What it is meant to become](docs/vision/vision.md), and [the plan](docs/vision/strategy.md). The group theory catalogue is organised by cluster. Each draft atom carries a stable identifier and a source record. [Group atom format and migration status](library/README.md).

Run the checks from the repository root.

```sh
python3 tools/validate_atoms.py
python3 tools/validate.py --report
python3 tools/gen_anchor_check.py --check
python3 tools/affected_tests.py --run   # the tests a change can affect
python3 -m pytest -q tests              # the full suite: minutes; add -n auto with pytest-xdist
```

The earlier analysis and category theory graph is described in [its schema](spec/SCHEMA.md). It is frozen.

## Working here

The library is written and reviewed by several agents in parallel, each on its own branch and worktree: Claude Code writes new atoms, and its subagents produce their SageMath and Lean evidence. OpenAI Codex curates and reviews the mathematics independently, and the owner decides what is merged. [AGENTS.md](AGENTS.md) is the contract they share, and [CLAUDE.md](CLAUDE.md) imports it. Every atom is a draft until the owner says otherwise.

## Licence

Apache-2.0: see [LICENSE](LICENSE). It covers everything in this repository, code and content alike.
