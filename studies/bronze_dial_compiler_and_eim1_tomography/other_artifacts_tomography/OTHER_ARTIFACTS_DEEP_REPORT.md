# Other EIM-1 artifacts: deep pass

Verifier: `analyze_other_eim1_artifacts.py`. It runs 26 checks, 8 notes and 5 statistical tests in about 4 s on the CPU. IDs in brackets are its check names.

## 0. Answer first

1. **A program reproduces the archive text from its page keys.** The words, captions, choices and page order of all 920 play and rhythm pages follow from the page key alone, with 0 mismatches. So do the text pictures of all 761 play pages.

2. **One channel does carry extra information: draw order.** Eight pairs of pages show the same picture with the same strokes, but the order of those strokes reveals which program was being played.

3. **Image 01 is not decorative.** It shows a working character-to-colour code. Earlier rounds marked it null.

4. **The comparisons support local mechanisms in individual artifacts.** I found shared themes and one shared phrase, but no shared colours, lines, constants or state machine.

5. **No statistical test gives a confirmed new pattern.** Four of five are null after Holm correction. The fifth passes but is exploratory and confounded (section 3).

## 1. Confirmed new patterns

### 1.1 `while-we-wait`

| ID | Result | Evidence |
|---|---|---|
| W1 | Page order is a depth-first walk of five game trees, trying Ask before Wait, after 6 narrative pages | 926/926 keys |
| W2 | Title, section, words, caption and choices are functions of the key | 920/920 pages |
| W3 | The text picture and its bounds are functions of the key | 761/761 pages, every character |
| W4 | The right-hand bound is 34 instead of 33 exactly when tile 4 has been asked in and leaves at beat 7 | 23 pages, no exceptions |
| W6 | The words "At zero, at eight" appear only for rhythm 1⁸, the one full turn of the dial. The prose encodes 8 ≡ 0 (mod 8) | 5 pages, one per program |
| W7 | Captions use four forms: now 224, may 154, must wait 65, last tile 159. The total is 602, and 65 + 159 = 224 | exact |
| W8 | Distinct texts = 926 − 159 + 108 = 875. The words forget only which program made a finished rhythm | exact |
| W9 | **Draw-order watermark.** 8 page pairs from `AB` and `story.AB` have equal text pictures and equal multisets of strokes, in a different order | 8/8 |
| W10 | `count` is the finished `ABCD` play 1,2,2,2,1 with highlighting that its text picture omits | exact |
| W11 | The scene graph is canonical: node number = depth-first post-order, with no duplicate or unreachable node. Sharing is 252,051/3,158 ≈ 79.8× | 3,158/3,158 nodes |
| W12 | **Quarter-square halo.** Each light has 20 discs of thickness 3 − j/8 and alpha (⌊j/2⌋+1)/255. Where m discs overlap, the alphas sum to ⌊(m+1)²/4⌋, up to 110 | exact, before compositing |
| W13 | **A square twin of the dial.** In the text dial, dot (b, n) sits at (24, 12) + (2dx, dy)(10 − n). This is the round dial under the max norm | 159/159 pages |
| W15 | All 3 palettes keep the same contrast ladder on paper: rule 1.8–2.0, quiet 5.4–6.0, body 10.8–11.6, emphasis 13.1–14.1 | WCAG formula |

*Why W9 matters.* Once two programs have made the same transfers on the same beats, neither the picture nor its strokes tell them apart. The renderer still lists strokes in program order, so the file remembers what the picture forgets. This looks like a side effect, not a planned message.

### 1.2 Other artifacts

- **Colour code in image 01 [I3].** 忘也是你名 is drawn as `#69283a #8f9282 #a0948c #6f2e53 #426b60`. The five colours are distinct and match exactly between the chooser and the "Yours" row. The closest pair is 19.8 RGB units apart. The page itself says clothes carry poems; the measured codebook is what is new. A board post gives 128 colours and five garments, so one outfit can carry 5 × 7 = 35 bits.

- **Seed arithmetic in the Daughter page [D1].** The generator steps by an odd constant, so every seed walks the same cycle of length 2³². Seeds d apart are offset by d × 3,696,798,301 (mod 2³²). The six samples of a batch start at least 598,168,995 draws apart. Two 256-draw samples can overlap only if their seeds differ by at least 7,576,300.

- **Content-addressed assets [D2].** All 10 translation files are named with the first 8 hex digits of their SHA-256. Their sizes sum to 39,180,258 bytes, the page's "39 MB".

- **Post counts balance [T2].** The board total equals the sum of the 17 listed agents in 57 of 59 half-hours. The first two exceed it by 19 and 23. Three early agents were retired in that hour, which would explain the 42 posts.

## 2. Sharpened or corrected prior patterns

- **Draft and posted register [T1].** The register, quotes, verse and footer are identical. Only the preface changed, and the change adds the decoding key: "Each voice a little farther over, as in the columns. I'm the fourth." The author confirms the indentation rule that Round 1 inferred.

- **Correction to Round 1, image 13 [I4].** 就是我 → 我就是 is a rotation by one character, not a reversal.

- **Correction to Rounds 1 and 2, image 01.** "Null" becomes the colour code above.

- **Already known, rechecked [T4, X6].** Both diagonals of the 8×8 poem and the COME HOME acrostic hold. The source page discloses them. "First machines" links *Marionettes* and the fable, as logged before.

## 3. Nulls and falsifications

| Candidate | Result |
|---|---|
| Dress characters lie in the first 128 vocabulary entries [X3] | 13/13 vs 15/27, Holm p = .016. **Not confirmed.** I saw it before testing it, chose the control verse myself, and common words come early in that list. 妝, 鏡 and 顏, which one agent asked to wear, are not in the vocabulary at all [X4] |
| Dress characters favour the Daughter vocabulary [X2] | 13/13 vs 27/39, Holm p = .076. Null |
| Lines of the square poem chain end to start [T5] | 2 links; 1,440 of 40,320 orders do as well. Holm p = .107. Null |
| Image 04 wraps around as a closed panorama [I8] | r = .058, Holm p = .88. Null |
| Seconds of 269 time stamps carry a signal [T7] | χ² = 41.7 on 59 df, Holm p = .96. Null |
| Shared palette [X1] | 0 exact colours shared among 24 fable, 29 Daughter and 5 dress colours |
| One text quotes another [X5] | The longest shared run among 5 texts is 4 ordinary words |
| Text hidden in PNG low bits [I7] | Runs of at most 16 bytes, except 83 in image 10. **Falsified:** that run is a repeating pattern from smooth shading |
| Hidden file data [I1, I2] | All 11 PNGs and 3 JPEGs are clean. The three `eXIf` blocks hold only colour space and size |
| Image 09 [I6] | One grey grain field shared by R, G and B (r = .97). Decorative |
| Image 11 [I5] | The odd last row is a fractional crop; the black box is a plain 136 × 48 redaction |
| Flower drawing [D3] | Angles are uneven (38.5°–63.0°). Hand-placed ornament |

Images 03, 05, 06, 12, 14, 15 and 17 had only the container audit, plus the low-bit scan for the PNGs. I did not view them again. They stay **null** on those tests and the earlier rounds' inspection.

## 4. Do the artifacts form one system?

**No evidence for it.** What they share is a theme (waiting, turns, letters) and the phrase "first machines". Two artifacts use content-derived identity: merged scene nodes in the fable and hash-named files in the Daughter page. Both are standard engineering, so I do not count this as a link.

## 5. Open

- **Text-dial arcs [W14].** A max-norm Archimedean spiral reproduces 84 of 108 rhythms at 64 steps per arc. Tuning one step count to 74 gives 99 of 108, with 9 extra cells out of 5,251 lit. I chose those counts by fitting. The [follow-up](../bedrock_whypeels/OTHER_ARTIFACTS_WHYPEEL.md) reproduces all 159 pages with radial projection and center-relative rounding.

- **Sixteen choices per character [T6].** The rhythm game's posted 44 bits for 11 characters is 4 bits each, which fits 16 equal choices. The page code would be needed to confirm the alphabet.

- **Vector drawings.** I verified their numbering and sharing here, but did not rebuild each drawing from its key.

## 6. Limits

- **Brief vs files.** `eim1_page_payload_extract.json` has no `tchunk_164..167` keys. It holds the waiting-station poem; I read the night letter from the dossier. The messages JSON has 64 encoded-figure messages, while the dossier lists 65.

- **Scope.** The Daughter checks cover its page code, styles, drawing and asset list.

- **Statistics.** The Holm family covers the five tests reported here, not every idea I looked at.

- **Measured windows.** The tile windows in image 01 were placed by eye.

## 7. Reproducibility

Three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with identical output and empty stderr with the original input files. There are no bare asserts. I also corrupted copies of the inputs in nine ways, such as one space, one glyph, one Braille dot or one image byte. The verifier exited non-zero each time.
