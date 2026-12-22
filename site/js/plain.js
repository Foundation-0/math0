/* math0 · plain.js: the menu button that turns the moving background off and leaves the page plain black.
 * Loaded in the head, so a saved choice applies before the first paint. The state is the class "plain" on <html>;
 * the drawing loops stop while it is set and start again on the "m0plain" event. */
(function () {
  "use strict";
  const root = document.documentElement, KEY = "m0-plain";
  const saved = () => { try { return localStorage.getItem(KEY) === "1"; } catch (e) { return false; } };
  function apply(plain) {
    root.classList.toggle("plain", plain);
    document.querySelectorAll(".bg-toggle").forEach((b) => {
      b.setAttribute("aria-pressed", String(plain));
      b.title = plain ? "Turn the moving background on" : "Turn the moving background off";
    });
    window.dispatchEvent(new Event("m0plain"));
  }
  root.classList.add("js");
  apply(saved());
  document.addEventListener("DOMContentLoaded", () => apply(root.classList.contains("plain")));
  document.addEventListener("click", (e) => {
    if (!e.target.closest(".bg-toggle")) return;
    const plain = !root.classList.contains("plain");
    try { localStorage.setItem(KEY, plain ? "1" : "0"); } catch (err) { /* private window: lasts for this page */ }
    apply(plain);
  });
  // the same choice in every open tab, and on pages restored by the Back button
  window.addEventListener("storage", (e) => { if (e.key === KEY || e.key === null) apply(saved()); });
  window.addEventListener("pageshow", (e) => { if (e.persisted) apply(saved()); });
})();
