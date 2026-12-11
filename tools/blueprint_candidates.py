"""List named blueprint items without a matching atom ID or migrated successor."""
import argparse
import csv
import json
import sys
from pathlib import Path

import yaml


LIBRARY = Path(__file__).resolve().parents[1] / "library"
BLUEPRINT = LIBRARY / "migration" / "source" / "blueprint"


def candidates(cluster):
    catalogue = {path.stem for path in (LIBRARY / "atoms").glob("*/*.yaml")}
    crosswalk = json.loads((LIBRARY / "migration" / "crosswalk.json").read_text())
    known = catalogue | {key for key, ids in crosswalk.items() if catalogue.intersection(ids)}
    for entry in yaml.safe_load((BLUEPRINT / "clusters.yaml").read_text())["clusters"]:
        if cluster and cluster not in (entry["id"], entry["directory"]):
            continue
        for anchor in entry["anchors"]:
            if anchor["id"] not in known:
                yield entry["id"], "cluster anchors", "anchor", anchor["id"], anchor["gist"]
        detail = BLUEPRINT / (entry["id"] + ".yaml")
        if not detail.is_file():
            continue
        for item in yaml.safe_load(detail.read_text())["route"]:
            for field in ("statements", "false_statements", "proofs"):
                for record in item.get(field, []):
                    if field == "proofs":
                        key = record["of"] + "." + record["slug"]
                        description = record["idea"]
                    else:
                        key, description = record["id"], record["gist"]
                    if key not in known:
                        yield entry["id"], item["slug"], field, key, description


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cluster", help="cluster ID or directory name")
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("cluster", "blueprint section", "kind", "candidate ID", "planned content"))
    writer.writerows(candidates(args.cluster))
