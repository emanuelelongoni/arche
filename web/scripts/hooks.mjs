// Lets a script read the site's own code: that leaves out the endings of files, as its bundler allows.
// Import this first, and the code of the site with `await import(…)`.
import { registerHooks } from "node:module";

registerHooks({
  resolve(name, context, next) {
    try {
      return next(name, context);
    } catch (e) {
      if (/^\.\.?\//.test(name)) return next(`${name}.ts`, context);
      throw e;
    }
  },
  load: (url, context, next) => next(url, url.endsWith(".json") ? { ...context, importAttributes: { type: "json" } } : context),
});
