# jutila-1973-lean

Formal reduction of the **Jutila (1973) moment conjecture** to six explicit
classical analytic estimates, kernel-verified in Lean 4 / Mathlib.

Companion Zenodo record (manuscript + artifact): `doi:10.5281/zenodo.24745418`.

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

- `gz_merged.lean` — the artifact (project root, compiled via `lake env lean`)
- `LEAN_ARTIFACT.md` — artifact report (architecture, atom table,
  regime coverage, honest limitations)
- `verification/` — kernel log extract (axioms, errors)
- `MANIFEST.sha256` — checksums of shipped files
- `LICENSE` — Apache-2.0 (code); companion manuscript CC-BY-4.0
