// Runs in page.html, where the desk shows one still picture of a page: puts it there, and tells the desk what the reader has marked, and which text a link means.
{
  const say = (m) => parent.postMessage({ desk: 1, ...m }, "*");
  const under = (node) => {
    const at = node.nodeType === 1 ? node : node.parentElement;
    const heads = [...document.querySelectorAll("h1, h2, h3")].filter((h) => h.compareDocumentPosition(at) & 4);
    return heads.at(-1)?.textContent.trim() ?? "";
  };
  let last = "";
  document.addEventListener("selectionchange", () => {
    const s = getSelection();
    const words = s.isCollapsed ? "" : s.toString().replace(/\s+/g, " ").trim().slice(0, 400);
    if (words === last) return;
    last = words;
    say({ marked: words, under: words ? under(s.anchorNode) : "" });
  });
  document.addEventListener("click", (e) => {
    const a = e.target.closest?.("a[data-text]");
    if (a) { e.preventDefault(); say({ open: a.dataset.text }); }
  });
  addEventListener("message", (e) => {
    if (e.source !== parent || e.data?.desk !== 1) return;
    if ("folds" in e.data) document.querySelectorAll("details").forEach((d) => (d.open = e.data.folds));
    if (e.data.page) {
      const { shell, attrs, html } = e.data.page;
      document.documentElement.className = shell;
      for (const [k, v] of Object.entries(attrs)) document.body.setAttribute(k, v);
      document.body.innerHTML = html;
    }
  });
  say({ empty: true });
}
