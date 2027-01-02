import { books } from "../../lib/books";
import { plan } from "../../lib/inquiries";
import { inline, plainText } from "../../lib/render";

// Reading and entry positions are used by old bookmarks and the landscape.
// Append the other texts in a separate table. A number in the graph below
// addresses readings first, then works. Only stable names leave the browser.
export function worksOf({ subjects, inquiries, readings }) {
  const works = [], courses = subjects.map(() => []);
  const add = (kind, href, title, about, t, q, needs, m) => {
    const n = [...new Set(needs.filter(Number.isInteger))];
    works.push({ kind, href, id: "page:" + href, h: inline(title), p: plainText(title), about: inline(about), t, q, n, m });
    return readings.length + works.length - 1;
  };
  const catalogue = [...books()];
  const linked = new Map(readings.map((r, i) => [r.d, i]));
  const byQuestion = new Map();
  const chapterEnd = new Map();
  const booksOf = new Map();
  const byTree = (id) => subjects.findIndex((s) => s.id === id);
  const position = (id) => inquiries.findIndex((x) => x.id === id);

  // The inquiry is a chance to put its main readings together. It has its
  // own mark. A full inquiry can also stand alone with chapters of its own.
  for (const tree of plan().trees) {
    const t = byTree(tree.id);
    for (const part of tree.treatises) for (const question of part.inquiries) {
      let q = position(question.id);
      if (q < 0 && !question.chapters.length) continue;
      if (q < 0) {
        const title = question.title || question.question;
        q = inquiries.push({ id: question.id, t, b: part.id, name: plainText(title), h: inline(title), q: inline(question.question), p: plainText(question.question) }) - 1;
      }
      const all = readings.flatMap((r, i) => r.q === q ? [i] : []);
      const spine = all.some((i) => readings[i].s) ? all.filter((i) => readings[i].s) : all;
      const href = "/inquiry/" + question.id;
      const intro = add("inquiry", href, question.title || question.question, question.question, t, q, spine, 5);
      const pages = [...spine, intro];
      question.chapters.forEach((c, i) => {
        pages.push(add("chapter", href + "/" + (i + 1), c.title, c.ask, t, q, [pages.at(-1)], 20));
      });
      byQuestion.set(question.id, pages);
      chapterEnd.set(question.id, pages.at(-1));
    }
  }

  // An author can name readings from any subject. Along a broader course,
  // place a synthesis beside the relevant questions, with no new dependence
  // between otherwise independent branches of mathematics.
  for (const b of catalogue) {
    const t = byTree(b.tree);
    const needs = b.readings.map((id) => linked.get(id));
    const i = add(b.kind, b.href, b.title, b.question, t, null, needs, Math.max(10, b.sections.length * 5));
    const work = works[i - readings.length];
    work.after = b.questions.map((id) => chapterEnd.get(id)).filter(Number.isInteger);
    if (b.kind === "subject") {
      for (const part of plan().trees[t].treatises) {
        const j = booksOf.get(part.id);
        if (j !== undefined) work.after.push(j);
      }
    }
    booksOf.set(b.kind === "treatise" ? b.plan : b.href, i);
  }

  for (const tree of plan().trees) {
    const course = courses[byTree(tree.id)];
    const include = (id) => {
      const i = booksOf.get(id);
      if (i !== undefined) course.push(i);
    };
    for (const part of tree.treatises) {
      for (const q of part.inquiries) course.push(...(byQuestion.get(q.id) ?? []));
      include(part.id);
    }
    include("/subject/" + tree.id);
    for (const b of catalogue) {
      if ((b.kind === "arc" || b.kind === "atlas") && b.subjects.includes(tree.id)) include(b.href);
    }
  }
  return { works, courses };
}
