// Tiny DOM helper. Text is always set with textContent (no innerHTML with user data).
export function h<K extends keyof HTMLElementTagNameMap>(
  tag: K,
  attrs: Record<string, string> = {},
  ...children: (Node | string)[]
): HTMLElementTagNameMap[K] {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, v);
  for (const c of children) el.append(typeof c === "string" ? document.createTextNode(c) : c);
  return el;
}

/** A drop zone that also opens a file picker on click. */
export function dropZone(
  label: string,
  opts: { directory?: boolean; accept?: string; multiple?: boolean },
  onFiles: (files: File[]) => void,
): HTMLElement {
  const input = h("input", { type: "file", hidden: "" });
  if (opts.accept) input.accept = opts.accept;
  if (opts.multiple) input.multiple = true;
  if (opts.directory) {
    input.setAttribute("webkitdirectory", "");
    input.multiple = true;
  }
  const zone = h("div", { class: "drop", tabindex: "0", role: "button" }, label, input);
  zone.addEventListener("click", () => input.click());
  zone.addEventListener("keydown", (e) => {
    if (e.key === "Enter" || e.key === " ") input.click();
  });
  input.addEventListener("change", () => onFiles([...(input.files ?? [])]));
  zone.addEventListener("dragover", (e) => {
    e.preventDefault();
    zone.classList.add("over");
  });
  zone.addEventListener("dragleave", () => zone.classList.remove("over"));
  zone.addEventListener("drop", (e) => {
    e.preventDefault();
    zone.classList.remove("over");
    onFiles([...(e.dataTransfer?.files ?? [])]);
  });
  return zone;
}

/** The project's status, in the margin of every page; below it, a note of the page's own. */
export function marginNote(own?: { label: string; body: (Node | string)[] }): HTMLElement {
  const note = (label: string, ...body: (Node | string)[]) => [h("strong", {}, label), h("p", {}, ...body)];
  return h("aside", { class: "margin-note", "aria-label": "Project status" },
    ...note("Research preview", "Not audited yet, and its formats will change."),
    ...(own ? note(own.label, ...own.body) : []));
}

/**
 * The frame shared by the screens other than the landing page: a heading and lede with the status, and an
 * optional note, in the margin, then a single reading column. Returns the column to fill.
 */
export function docPage(
  root: HTMLElement,
  opts: { title: string; lede: string | (Node | string)[]; note?: { label: string; body: (Node | string)[] } },
): HTMLElement {
  const lede = typeof opts.lede === "string" ? [opts.lede] : opts.lede;
  const head = h("section", { class: "doc-head", "aria-labelledby": "page-title" },
    h("div", {}, h("h1", { id: "page-title" }, opts.title), h("p", { class: "lede" }, ...lede)),
    marginNote(opts.note));
  const body = h("div", { class: "doc" });
  root.append(head, body);
  return body;
}

/** Text with `backticks` rendered as inline code. */
export function withCode(text: string): (Node | string)[] {
  return text.split(/`([^`]+)`/).map((part, i) => (i % 2 ? h("code", {}, part) : part));
}
