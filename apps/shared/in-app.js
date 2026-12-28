// Runs in every page of the site before its own scripts, in both apps. The site itself knows nothing of the apps.
(() => {
  if (window.top !== window) return;
  const app = window.archeApp ?? window.webkit?.messageHandlers?.archeApp;

  // The tabs lead home, so the name at the top of each page is not needed. A sheet of our own leaves the page's elements alone.
  const style = new CSSStyleSheet();
  style.replaceSync(".top__home { display: none !important; } body { -webkit-touch-callout: default; }");
  document.adoptedStyleSheets = [...document.adoptedStyleSheets, style];

  // A web view has no list of downloads: a file made by the page, such as the copy of the desk, goes to the app, which asks where to put it.
  const hand = async (a) => {
    const blob = await (await fetch(a.href)).blob();
    const read = new FileReader();
    read.onload = () => app.postMessage(JSON.stringify({ save: a.download || "arche", type: blob.type, data: read.result.slice(read.result.indexOf(",") + 1) }));
    read.readAsDataURL(blob);
  };
  const ours = (a) => app && a?.hasAttribute("download") && a.href.startsWith("blob:");
  const click = HTMLAnchorElement.prototype.click;
  HTMLAnchorElement.prototype.click = function () {
    if (ours(this)) void hand(this);
    else click.call(this);
  };
  addEventListener(
    "click",
    (e) => {
      const a = e.target instanceof Element ? e.target.closest("a") : null;
      if (!ours(a)) return;
      e.preventDefault();
      void hand(a);
    },
    true,
  );
})();
