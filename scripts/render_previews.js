#!/usr/bin/env node
/* Render the social preview card and icons for the math0 site from site/og/card.html.
 *
 *   python -m http.server -d site 8765 &      # serve the site
 *   node scripts/render_previews.js           # writes site/og.jpg and site/apple-touch-icon.png
 *
 * Needs Playwright with Chromium. The card shows no counts, so it does not go stale as results land.
 */
const path = require("path");
const { chromium } = require("playwright");

const BASE = process.env.SITE_URL || "http://localhost:8765";
const OUT = path.resolve(__dirname, "..", "site");

(async () => {
  const browser = await chromium.launch({ args: ["--use-gl=angle", "--use-angle=swiftshader", "--enable-unsafe-swiftshader"] });
  const shots = [
    { mode: "og", w: 1200, h: 630, file: "og.jpg", type: "jpeg" },
    { mode: "icon", w: 180, h: 180, file: "apple-touch-icon.png", type: "png" },
  ];
  for (const s of shots) {
    const page = await browser.newPage({ viewport: { width: s.w, height: s.h }, deviceScaleFactor: 1 });
    await page.goto(`${BASE}/og/card.html?mode=${s.mode}`, { waitUntil: "networkidle" });
    await page.waitForFunction(() => document.body.dataset.ready === "1");
    await page.evaluate(() => document.fonts.ready);
    await page.waitForTimeout(1500);
    const opts = { path: path.join(OUT, s.file), type: s.type };
    if (s.type === "jpeg") opts.quality = 88;
    await page.screenshot(opts);
    console.log("wrote", path.relative(process.cwd(), opts.path));
    await page.close();
  }
  await browser.close();
})();
