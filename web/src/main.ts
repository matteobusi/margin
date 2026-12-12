import "./style.css";
import { BRAND } from "./brand";
import { h } from "./dom";
import { renderHome } from "./pages/home";
import { renderProve } from "./pages/prove";
import { renderVerify } from "./pages/verify";
import { renderAbout } from "./pages/about";
import { renderExamples } from "./pages/examples";

interface Route {
  title: string;
  render: (root: HTMLElement) => void;
}

const routes: Record<string, Route> = {
  "/": { title: `${BRAND.name} — Private proofs for Lean 4`, render: renderHome },
  "/examples": { title: `Example receipts — ${BRAND.name}`, render: renderExamples },
  "/prove": { title: `Create a receipt — ${BRAND.name}`, render: renderProve },
  "/verify": { title: `Verify a receipt — ${BRAND.name}`, render: renderVerify },
  "/about": { title: `Trust model — ${BRAND.name}`, render: renderAbout },
};

// The landing page keeps its masthead pared back to a single in-page link; the other screens
// get the full navigation.
const homeNav: [string, string][] = [["#faq", "FAQ"]];
const appNav: [string, string][] = [
  ["#/examples", "Examples"],
  ["#/prove", "Create"],
  ["#/verify", "Verify"],
  ["#/about", "Trust model"],
];

const root = document.getElementById("app")!;
const nav = document.getElementById("nav")!;
let rendered: string | null = null;

/** Scroll to an element of the current view and move keyboard focus to it. */
function jumpTo(target: HTMLElement) {
  if (!target.hasAttribute("tabindex")) target.setAttribute("tabindex", "-1");
  target.scrollIntoView({ block: "start" });
  target.focus({ preventScroll: true });
}

function route() {
  const hash = location.hash;
  // Hash routing: "#/…" names a screen. Anything else (such as "#faq" typed or bookmarked) is an
  // anchor on the landing page.
  const path = hash.startsWith("#/") ? hash.slice(1) : "/";
  const anchor = hash.length > 1 && !hash.startsWith("#/") ? hash.slice(1) : null;
  const r = routes[path] ?? routes["/"];
  const key = routes[path] ? path : "/";
  const first = rendered === null;

  root.replaceChildren();
  r.render(root);
  rendered = key;
  document.title = r.title;
  document.body.dataset.route = key === "/" ? "home" : key.slice(1);

  nav.replaceChildren(...(key === "/" ? homeNav : appNav).map(([href, label]) => {
    const a = h("a", { href }, label);
    if (href === `#${key}`) a.setAttribute("aria-current", "page");
    return a;
  }));

  const target = anchor ? document.getElementById(anchor) : null;
  if (target) jumpTo(target);
  else {
    window.scrollTo(0, 0);
    // After an in-app navigation, start keyboard focus at the new screen's content.
    if (!first) root.focus({ preventScroll: true });
  }
}

// In-page links ("#faq", "#app") scroll within the current view instead of going through the router.
// The wordmark on the landing page itself scrolls back to the top.
document.addEventListener("click", (e) => {
  if (e.defaultPrevented || e.button !== 0 || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
  const a = (e.target as Element | null)?.closest?.("a");
  const href = a?.getAttribute("href");
  if (!href || !href.startsWith("#")) return;
  if (href.startsWith("#/")) {
    if (href === `#${rendered}` && href === location.hash) {
      e.preventDefault();
      window.scrollTo(0, 0);
      root.focus({ preventScroll: true });
    } else if (href === "#/" && rendered === "/" && !location.hash.startsWith("#/")) {
      // On the landing page reached as "/" or "/#faq": go to the canonical "#/" without a re-render.
      e.preventDefault();
      history.pushState(null, "", "#/");
      window.scrollTo(0, 0);
      root.focus({ preventScroll: true });
    }
    return;
  }
  const target = document.getElementById(href.slice(1));
  if (target) {
    e.preventDefault();
    jumpTo(target);
  }
});

document.getElementById("brand-name")!.textContent = BRAND.name;
window.addEventListener("hashchange", route);
route();
