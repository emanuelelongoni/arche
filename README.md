# Archē

Archē is an open mathematical library for long-term study. The group theory catalogue is organised by cluster. Each draft atom carries a stable identifier and a source record. [Group atom format and migration status](library/README.md).

Run the checks from the repository root.

```sh
python3 tools/validate_atoms.py
python3 tools/validate.py --report
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
```

The earlier analysis and category theory graph is described in [its schema](spec/SCHEMA.md).

## Licence

Apache-2.0: see [LICENSE](LICENSE). It covers everything in this repository, code and content alike.
