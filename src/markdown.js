import katex from "katex";
import MarkdownIt from "markdown-it";

const markdown = new MarkdownIt({
  html: false,
  linkify: true,
  typographer: false,
});
// Local report filenames ending in .md are not public domain names.
markdown.linkify.set({ fuzzyLink: false });

// Interactive figures: a fenced block
//   ```widget cone
//   group: A2
//   w: s
//   fallback: figures/a2-short-argument.svg   (optional static figure, shown until the widget loads)
//   alt: …                                    (its alternative text)
//   caption: …                                (one line below the figure; formulas in \( \))
//   ```
// renders as a <figure> that src/widgets/load.js fills in; the other lines are the widget's
// parameters (see the module of each type in src/widgets/).
const defaultFence = markdown.renderer.rules.fence;
markdown.renderer.rules.fence = (tokens, index, options, env, self) => {
  const [kind, type] = tokens[index].info.trim().split(/\s+/);
  if (kind !== "widget" || !type) return defaultFence(tokens, index, options, env, self);
  const { fallback, alt, caption, ...config } = parseWidgetBlock(tokens[index].content);
  const image = fallback ? `<img src="${escapeHTML(fallback)}" alt="${escapeHTML(alt ?? "")}">` : "";
  return `<figure class="widget-block" data-widget="${escapeHTML(type)}" data-config="${escapeHTML(JSON.stringify(config))}">`
    + `<div class="widget-slot${fallback ? "" : " empty"}">${image}</div>`
    + (caption ? `<figcaption>${renderMathText(caption)}</figcaption>` : "")
    + "</figure>\n";
};

/** The `key: value` lines of a ```widget block. */
export function parseWidgetBlock(content) {
  const config = {};
  for (const line of String(content).split("\n")) {
    const match = /^\s*([a-z]+)\s*:\s*(.*?)\s*$/.exec(line);
    if (match) config[match[1]] = match[2];
  }
  return config;
}

export function escapeHTML(value) {
  return String(value)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;");
}

function formulaHTML(tex, displayMode) {
  const rendered = katex.renderToString(tex.trim(), {
    displayMode,
    throwOnError: false,
    strict: "ignore",
    trust: false,
    output: "htmlAndMathml",
  });
  const tag = displayMode ? "div" : "span";
  return `<${tag} class="${displayMode ? "math-display" : "math-inline"}">${rendered}</${tag}>`;
}

/** Plain summary text with explicit mathematical spans; never creates links
 * or block elements inside cards, table cells or the page lead. */
export function renderMathText(source) {
  let result = "", offset = 0;
  const text = String(source || "");
  for (const match of text.matchAll(/\\\([\s\S]*?\\\)|\\\[[\s\S]*?\\\]|\$\$[\s\S]*?\$\$/g)) {
    result += escapeHTML(text.slice(offset, match.index));
    result += formulaHTML(match[0].slice(2, -2), false);
    offset = match.index + match[0].length;
  }
  return result + escapeHTML(text.slice(offset));
}

function escapeLinkLabel(label) {
  return label.replace(/([[\]\\])/g, "\\$1");
}

export function renderMarkdown(source, resolve, { missingLinks = "link", pageTitle } = {}) {
  // The page already renders this heading. Omit only an exact duplicate in
  // the displayed body; the saved note and original source stay unchanged.
  const title = /^\s*# ([^\n]+)\r?\n/.exec(source);
  if (pageTitle && title?.[1].trim() === pageTitle.trim()) source = source.slice(title[0].length);
  const fragments = [];
  const stashCode = (value) => {
    const token = `SITECODE${fragments.length}TOKEN`;
    fragments.push([token, value]);
    return token;
  };
  let prepared = source
    .replace(/(?:^|\n)(`{3,}|~{3,})[^\n]*\n[\s\S]*?\n\1[ \t]*(?=\n|$)/g, stashCode)
    .replace(/`+[^`\n]*`+/g, stashCode);

  const formulas = [];
  const stashMath = (displayMode) => (value) => {
    const token = `SITEMATH${formulas.length}TOKEN`;
    formulas.push({ token, html: formulaHTML(value.slice(2, -2), displayMode), displayMode });
    return displayMode ? `\n\n${token}\n\n` : token;
  };
  prepared = prepared
    .replace(/\\\[[\s\S]*?\\\]/g, stashMath(true))
    .replace(/\\\([\s\S]*?\\\)/g, stashMath(false))
    .replace(/\$\$[\s\S]*?\$\$/g, stashMath(true))
    .replace(/\[\[([^\]|]+)(?:\|([^\]]+))?\]\]/g, (_, rawId, text) => {
      const id = rawId.trim();
      const target = resolve?.(id);
      const label = text ?? target?.title ?? id;
      return `[${escapeLinkLabel(label)}](${target?.href ?? `#/c/${id}`})`;
    });
  for (const [token, value] of fragments) prepared = prepared.replaceAll(token, () => value);

  let html = markdown.render(prepared);
  for (const formula of formulas) {
    if (formula.displayMode) {
      html = html.replace(`<p>${formula.token}</p>\n`, () => `${formula.html}\n`);
    }
    html = html.replaceAll(formula.token, () => formula.html);
  }

  html = html.replace(/<a href="#\/(c|exp)\/([a-z0-9-]+)">/g, (_, kind, id) => {
    const target = resolve?.(id);
    const title = target?.summary ? ` title="${escapeHTML(target.summary)}"` : "";
    const missing = target ? "" : " missing";
    return `<a class="wiki${kind === "exp" ? " exp" : ""}${missing}" data-id="${id}" href="#/${kind}/${id}"${title}>`;
  });
  if (missingLinks === "text") {
    html = html.replace(/<a class="wiki(?: exp)? missing"[^>]*>([\s\S]*?)<\/a>/g,
      '<span class="wiki missing" title="原文引用的页面未包含在当前项目中">$1</span>');
  }

  const headings = [];
  html = html.replace(/<h2>([\s\S]*?)<\/h2>/g, (_, inner) => {
    const id = `sec-${headings.length + 1}`;
    headings.push({ id, text: inner.replace(/<[^>]+>/g, "") });
    return `<h2 id="${id}">${inner}</h2>`;
  });

  return { html, headings };
}
