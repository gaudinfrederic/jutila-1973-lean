# jutila-1973-lean

Formal reduction of the **Jutila (1973) moment conjecture** to six explicit
classical analytic estimates, kernel-verified in Lean 4 / Mathlib.

Companion Zenodo record (manuscript + artifact): `doi:10.5281/zenodo.24745418`.

## v2.0.0 (2026-12-03) - sharp exponent manuscript

This version adds the v2 mathematical manuscript `jutila_moments.pdf/.tex`.
Building on the v1 reduction, the manuscript works out the sharp
logarithmic exponent `2m^2-m` (primitive fundamental discriminants, all
real `m>1`, all `Y>=2`), the `+1` lift on the imprimitive family `S(X)`,
small-`m` bounds, and the matching lower bound giving the **exact order**
`XY^m(log X)^{2m^2-m}` on the window `X^eps <= Y <= X^{1-alpha}`
(unconditionally for `Y <= X^{2/3-alpha}`), proved by a bilinear
resonator architecture whose per-component verification depth is stated
plainly in the manuscript appendix "verification status".

It also adds `gz_sharp_bricks.lean`, a supplementary kernel-checked
formalization of the v2 combinatorial/algebraic bookkeeping (monotone
simplex identities, Abel telescoping, cluster-weight bounds). Status:
compiles exit 0; 5 specification `sorry`s remain and are enumerated in
`LEAN_ARTIFACT.md` — it is a specification artifact, not a finished
certificate of the sharp theorem. `gz_merged.lean` (v1) is unchanged
and remains zero-sorry.

Errata pass (same day, external audit + independent re-derivation):
the dyadic-tail proof of the m=7/4 lemma was rewritten (integer-moment
interpolation valid for r<=8), a vestigial exponent gamma(m) in the
multifractal theorem corrected, Gauss/Ramanujan sum tau_k formulas
repaired, and the lower bound was first excised, then reinstated in
corrected form via the bilinear resonator (Section sec:lower).

## The artifact

`gz_merged.lean` — 10 797 lines, single file, namespace
`JutilaPV.GZMerge`, md5 `877a8bc6aa81d2e7eb3c150392dc72c0`.

```lean
theorem jutila_1973_all_m_of_atoms (A : GZMergeAtoms) (m : ℝ) (hm : 0 < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (S : ImprimitiveQuadraticFamily X),
        momentImprim S m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂
```

Kernel status: `lake env lean gz_merged.lean` → **exit 0**, zero `sorry`,
all `#print axioms` → `[propext, Classical.choice, Quot.sound]`
(see `verification/gz_final_axioms.txt`).

## What is proved vs what is assumed

- **Proved (kernel)** : the entire reduction chain — Kronecker character
  classification, Gauss-sum Pólya–Vinogradov (C=2), imprimitive lifting,
  Hölder interpolation to all `m > 0`, edge/smoothed moment assembly,
  plus the Dirichlet GRH itself (`grh_dirichlet`, real proof from
  grh-lean/Alpöge 2026 — not an axiom).
- **Assumed (6 fields of `GZMergeAtoms`, classified literature debt)** :
  three shifted-moment bounds (Gao–Zhao Thm 1.1 transported to six
  primitive classes, GRH-guarded), pointwise truncated Perron
  (`X^{1/25}≤Y≤X`, GRH), smoothed Perron (Mellin cut `Icc 0 X`, GRH),
  and the unconditional `X^{49/50}` edge sieve bound (Heath-Brown 1995
  Cor 2, itself reduced to `HB95SieveHyp` in-file).

Honest scope: a certified *reduction* to published estimates — not a
from-scratch Lean proof of them. Details: `LEAN_ARTIFACT.md` §7.

## Build

This repo is a self-contained Lake project: `lakefile.toml` pins the
grh-lean host project (`lsernau/grh-lean @ 72fead1`, subdir
`grh-compact`, which supplies `import Main` — the proved GRH — and
pulls mathlib `56a00585…` transitively). `lean-toolchain` pins
`leanprover/lean4:v4.35.0`. The artifact does not compile on Mathlib
alone.

```bash
git clone <this-repo> && cd jutila-1973-lean
lake exe cache get          # mathlib prebuilt objects
lake build                  # builds GRH libs (Lib, New, Main) + deps
lake env lean gz_merged.lean   # exit 0
```

## Layout

- `gz_merged.lean` — the v1 artifact (project root, compiled via `lake env lean`)
- `gz_sharp_bricks.lean` — v2 supplementary combinatorial bricks (5 specification sorrys)
- `jutila_moments.tex` / `jutila_moments.pdf` — v2 manuscript (sharp exponent)
- `LEAN_ARTIFACT.md` — artifact report (architecture, atom table,
  regime coverage, honest limitations)
- `verification/` — kernel log extract (axioms, errors)
- `MANIFEST.sha256` — checksums of shipped files
- `LICENSE` — Apache-2.0 (code); companion manuscript CC-BY-4.0
