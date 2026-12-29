"""Claim only the certificates reserved by the main plan. Uses the existing shared board."""
import argparse
import sys
from unittest.mock import patch

import astra_work as w

LANES = ("claims", "atoms", "proofs")


def lane_of(library, row):
    _, tree, _, unit, *_ = row
    if unit.startswith("file:"):
        return "claims" if "claims" in library.here else None
    if not unit.startswith("atom:"):
        return None
    kind = w.field("kind", tree.read(tree.atoms[unit[5:]]))
    if kind == "proof" and unit in library.ours:
        return "proofs"
    if kind in ("solution", "witness", "example") and kind in library.here:
        return "atoms"
    return None


def select(lane, library, claims):
    # Exclude old jobs, even expired ones. Only the original queue may resume them.
    prior = {u for c in claims if c["kind"] == "certify" and c["state"] != "back" for u in c["units"]}
    scan = w.uncertified

    def reserved(lib, busy, dealt):
        rows = scan(lib, busy | prior, dealt, everything=True)
        return [r for r in rows if lane_of(lib, r) == lane]

    with patch.object(w, "uncertified", reserved), patch.object(w, "CERTIFY", min(w.CERTIFY, 5)):
        piece = w.to_certify(library, claims)
    if piece:
        piece["sol_lane"] = lane
    return piece


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="action", required=True)
    cmd.add_parser("next").add_argument("lane", choices=LANES)
    for act in ("save", "finish"):
        p = cmd.add_parser(act)
        p.add_argument("name")
        if act == "save":
            p.add_argument("-m", default="work so far")
        else:
            p.add_argument("--report", required=True)
    a = parser.parse_args()
    w.astra.NAME = "Sol"
    if a.action == "next":
        # No general queue, review, automatic equivalence record, or other worker's follow-up.
        def choose(kind, claims, library, plan, records, lane):
            for c in claims:
                # Astra keeps sol_lane for attribution on replies. select still excludes all its units.
                if (c.get("sol_lane") == a.lane and c.get("round", 1) == 1
                        and c["state"] == "working" and w.holds(c, claims)):
                    sys.exit(f"Busy: {c['name']} holds this lane. Do not start a second worker.")
            return select(a.lane, library, claims)
        with patch.object(w, "choose", choose), patch.object(w, "note_same", lambda *args: 0):
            return w.main(["next", "certify"])
    c = w.held(a.name)
    if c.get("sol_lane") not in LANES or c["kind"] != "certify" or c.get("round", 1) != 1 or w.age(c) >= w.STALE:
        sys.exit("Not a live first-round Sol certificate in this checkout.")
    return w.main(sys.argv[1:])


if __name__ == "__main__":
    sys.exit(main())
