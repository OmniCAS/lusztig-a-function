// Small DOM helpers shared by the interactive figures (src/widgets/*.js).

export function h(tag, attrs = {}, ...children) {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs ?? {})) {
    if (v === undefined || v === null || v === false) continue;
    if (k.startsWith("on")) el.addEventListener(k.slice(2), v);
    else el.setAttribute(k, v === true ? "" : v);
  }
  for (const c of children.flat()) if (c !== null && c !== undefined && c !== false) el.append(c instanceof Node ? c : String(c));
  return el;
}

/** Inline mathematics in the math font: "_X", "_{…}" become subscripts and "^{…}" superscripts. */
export function m(s) {
  const el = h("span", { class: "wx-m" });
  const re = /([_^])(\{([^}]*)\}|([A-Za-z0-9]))/g;
  let at = 0, match;
  const text = String(s);
  while ((match = re.exec(text))) {
    if (match.index > at) el.append(text.slice(at, match.index));
    el.append(h(match[1] === "_" ? "sub" : "sup", {}, match[3] ?? match[4]));
    at = re.lastIndex;
  }
  if (at < text.length) el.append(text.slice(at));
  return el;
}

export const reducedMotion = () => window.matchMedia?.("(prefers-reduced-motion: reduce)").matches;

export function segmented(items, current, onPick) {
  return h("div", { class: "wx-seg", role: "group" }, items.map(([key, label, title]) =>
    h("button", { type: "button", class: key === current ? "on" : "", title, "aria-pressed": key === current ? "true" : "false", onclick: () => onPick(key) }, label)));
}

export const button = (label, onclick, attrs = {}) => h("button", { type: "button", class: "wx-btn", onclick, ...attrs }, label);

/** "s1s2" → "s₁s₂": generator names as the pictures print them (block parameters may use digits). */
export const printed = (name) => String(name).replace(/s(\d)/g, (_, d) => `s${"₀₁₂₃₄₅₆₇₈₉"[d]}`);

/** The element whose reduced word (lexicographically smallest) spells `name` ("e" for the identity). */
export const byName = (G, name) => G.words.findIndex((_, w) => G.name(w) === printed(name));

/** Re-render on demand while the figure is on the page; timers stop once it has been removed. */
export function timer() {
  let id = null;
  return {
    stop() { if (id) { clearTimeout(id); id = null; } },
    later(el, ms, fn) { id = setTimeout(() => { id = null; if (el.isConnected) fn(); }, ms); },
    get running() { return id !== null; },
  };
}
