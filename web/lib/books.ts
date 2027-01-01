// Only books which have a page in this edition, under their public names.
// The plan's name for a treatise is often different from its URL.
import { plan } from "./inquiries";
import { arcs, subjects, treatises, turns } from "./treatises";

export function* books() {
  const { trees, arcs: across, turns: atlas } = plan();
  const home = new Map(trees.flatMap((t) => t.treatises.flatMap((b) => b.inquiries.map((q) => [q.id, t.id] as const))));
  for (const [kind, texts] of [["treatise", treatises()], ["subject", subjects()], ["arc", arcs()], ["atlas", turns()]] as const) {
    for (const t of texts.values()) {
      const tree = trees.find((s) => s.id === t.tree);
      const turn = atlas.find((a) => a.id === t.plan);
      const questions = kind === "arc" ? across.find((a) => a.id === t.plan)!.steps.map(([q]) => q)
        : kind === "atlas" ? [turn!.root, ...turn!.through]
        : tree!.treatises.filter((b) => kind === "subject" || b.id === t.plan).flatMap((b) => b.inquiries.map((q) => q.id));
      yield {
        ...t, href: `/${kind}/${t.name}`, kind, questions,
        subjects: tree ? [tree.id] : [...new Set(questions.map((q) => home.get(q)!))],
        where: tree?.title ?? t.subject,
      };
    }
  }
}
