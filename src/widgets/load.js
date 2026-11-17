// Mounts the interactive figures of a rendered page. A ```widget <type> block in the Markdown
// (src/markdown.js) becomes <figure class="widget-block" data-widget data-config> with a static
// figure or a placeholder inside; when the figure comes near the viewport, the module of its type
// is imported and replaces the placeholder. If the import or the mount fails, the static figure
// stays. Pages without such blocks load nothing.

import { tr } from "../i18n.js";

const LOADERS = {
  chambers: () => import("./chambers.js"),
  folds: () => import("./folds.js"),
  cone: () => import("./cone.js"),
};

let observer = null;
const watched = new Set();

async function mountFigure(figure) {
  const slot = figure.querySelector(".widget-slot");
  if (!slot || figure.dataset.mounted) return;
  figure.dataset.mounted = "loading";
  try {
    const module = await LOADERS[figure.dataset.widget]();
    if (!figure.isConnected) return;
    const config = JSON.parse(figure.dataset.config || "{}");
    const host = document.createElement("div");
    host.className = "widget";
    module.mount(host, config);
    slot.replaceWith(host);
    figure.dataset.mounted = "yes";
  } catch (error) {
    console.error(`widget ${figure.dataset.widget}:`, error);
    figure.dataset.mounted = "failed";
    const note = document.createElement("p");
    note.className = "widget-error";
    note.textContent = tr("交互图没有加载成功；上面是静态的图。", "The interactive figure could not be loaded; the picture above is static.");
    if (!slot.querySelector("img")) note.textContent = tr("交互图没有加载成功。", "The interactive figure could not be loaded.");
    slot.after(note);
  }
}

export function loadWidgets(root) {
  const figures = [...root.querySelectorAll("figure.widget-block[data-widget]:not([data-mounted])")].filter((f) => LOADERS[f.dataset.widget]);
  for (const f of [...watched]) if (!f.isConnected) { observer?.unobserve(f); watched.delete(f); }
  if (!figures.length) return;
  if (!("IntersectionObserver" in window)) { figures.forEach(mountFigure); return; }
  observer ??= new IntersectionObserver((entries) => {
    for (const entry of entries) {
      if (!entry.isIntersecting) continue;
      observer.unobserve(entry.target);
      watched.delete(entry.target);
      mountFigure(entry.target);
    }
  }, { rootMargin: "300px 0px" });
  for (const f of figures) { watched.add(f); observer.observe(f); }
}
