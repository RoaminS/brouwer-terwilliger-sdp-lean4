# Formal Lean 4 Three-Point Terwilliger / Schrijver SDP Bounds (`A(26, 12, 12) ≤ 82`, `A(17, 6) ≤ 340`, `A(18, 6) ≤ 680`)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of rationalized **three-point Terwilliger / Schrijver semidefinite programming** positivity (`BrouwerSDP.terwilliger_ldl`, `BrouwerSDP.schrijver_projection`), certifying:

| Theorem (`Challenge.lean` / `Solution.lean`) | Result | CSV transcribed (2026-12-13) | Method certified in Lean 4 |
|---|---|---|---|
| `BrouwerSDP.A_26_12_12` | **$A(26, 12, 12) \le 82$** | `54–83` → **`54–82`** (strict improvement vs. CSV) | 6 Johnson stabilizer SDP blocks (`LDLᵀ`) + distance-18 cardinality cut + triplet symmetrization |
| `BrouwerSDP.A_17_6` | **$A(17, 6) \le 340$** | `340` (Schrijver 2005) | Binary Terwilliger characters + local cut |
| `BrouwerSDP.A_18_6` | **$A(18, 6) \le 680$** | `673` (4-pt GMS; Schrijver 2005 3-pt = 680) | Shortening from `A(17, 6) ≤ 340` |
| `BrouwerSDP.terwilliger_ldl` | `0 ≤ triLDL C R B I D L φ` | General | Rational `LDLᵀ` triple-sum positivity (`Type 0` index types) |
| `BrouwerSDP.schrijver_projection` | `0 ≤ projected X C B I R D L` | General | Arbitrary-degree bit-difference harmonic projection positivity |

*(Combined with our companion repository [`RoaminS/brouwer-cw-bounds-lean4`](https://github.com/RoaminS/brouwer-cw-bounds-lean4), this certifies **38 strict upper-bound improvements** relative to the historical values transcribed in the respective CSV files from Andries Brouwer's `A(n, d, w)` snapshots.)*

## Scope, `Type 0` Universe, and Honesty Notes

- **`Type 0` scope in `terwilliger_ldl`**: The general triple-sum `LDLᵀ` lemma `BrouwerSDP.terwilliger_ldl` quantifies over `α β ι ρ : Type` (`Type 0`), which covers all finite combinatorial index sets (`Fin n`, `Word n`, orbits). The code-bound theorems `A_26_12_12`, `A_17_6`, `A_18_6`, and `schrijver_projection` operate directly on concrete `Fin n → Bool` words.
- **Lean vs. Python scope**: The 5 theorems above are certified inside the Lean 4 kernel. Five additional historical Schrijver certificates in `deliverable/sdp_certs_v1.json` (`A(19,6) ≤ 1280`, `A(20,8) ≤ 274`, `A(23,8,11) ≤ 1288`, `A(22,10,10) ≤ 72`, `A(24,8,11) ≤ 2142`) are verified in exact rational arithmetic by `deliverable/verify_sdp_v1.py` outside Lean.
- **Historical comparison scope (transcribed CSV inputs)**: `A(26, 12, 12) ≤ 82` strictly improves the historical upper bound `83` (interval `[54, 83]`) recorded in [`deliverable/brouwer_sdp_updates_v1.csv`](deliverable/brouwer_sdp_updates_v1.csv), reported as transcribed from the author's December 13, 2026 retrieval of Brouwer's `Andw.html`, without closing `[54, 82]` and without claiming exhaustive bibliographic priority over unmerged literature. The raw third-party HTML files (`Andw.html`, `binary-1.html`) are not redistributed in this Apache-2.0 repository; `deliverable/verify_sdp_v1.py` verifies all rational certificates and 18 mutations standalone and checks local `logs/Andw.html` / `logs/binary-1.html` hashes only when present.
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `BrouwerSDP.lean`, `BrouwerSDP/*.lean`). `Challenge.lean` (49 lines, 2.45 KiB) intentionally contains **5 deliberate `sorry` placeholders** as the Palomar audit surface.

## Historical Snapshot Provenance (2026-12-13)

For audit provenance (without redistributing third-party HTML), the archived Brouwer HTML pages retrieved on `2026-12-13` (also recorded in `deliverable/sdp_certs_v1.json`) had the following URLs and SHA-256 digests:

| Table | Retrieval URL (`2026-12-13`) | Archived HTML SHA-256 |
|---|---|---|
| `Andw.html` | `https://aeb.win.tue.nl/codes/Andw.html` | `5ba1198dcdb518589100468901ef2d3322675a19f36bb7e704495fdf4e1f63b2` |
| `binary-1.html` | `https://aeb.win.tue.nl/codes/binary-1.html` | `68a01308c25edc51cf133ef30e092b6f5e227403ab274f4883ab6798ce3211fa` |

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (5 declarations)
lake comparator --config comparator.json

# 3. Independently verify strict & polished A(26,12,12) duals, 5 historical Schrijver duals, and 18 mutations
python3 -B deliverable/verify_sdp_v1.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- Exact rational certificates & verifier: [`deliverable/sdp_certs_v1.json`](deliverable/sdp_certs_v1.json) · [`deliverable/brouwer_sdp_updates_v1.csv`](deliverable/brouwer_sdp_updates_v1.csv) · [`deliverable/verify_sdp_v1.py`](deliverable/verify_sdp_v1.py)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
