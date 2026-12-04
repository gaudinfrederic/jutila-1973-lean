# Formal reduction of Jutila's 1973 conjecture to six literature statements, in Lean 4 / Mathlib with grh-lean

**Artifact**: `gz_merged.lean` - 10,797 lines, namespace `JutilaPV.GZMerge`
**Fingerprint**: md5 `877a8bc6aa81d2e7eb3c150392dc72c0`
**Kernel status**: `lake env lean` -> EXIT=0, 0 errors, 0 `sorry`
**Axioms**: `[propext, Classical.choice, Quot.sound]` on all 12 `#print axioms`

---

## 1. Result

The file establishes, for every real `m > 0`, every `X >= 2` and every
`Y >= 2`, the Jutila (1973) moment bound over families of imprimitive
quadratic characters - **conditionally on an explicit package of
6 literature statements** (structure `GZMergeAtoms`), with no additional
axioms and no `sorry`.

```lean
theorem jutila_1973_all_m_of_atoms (A : GZMergeAtoms) (m : ℝ) (hm : 0 < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (S : ImprimitiveQuadraticFamily X),
        momentImprim S m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂          -- l.10786

theorem jutila_1973_unconditional_of_atoms (A : GZMergeAtoms) (m : ℝ)
    (hm : (1 / 2 : ℝ) < m) : <same conclusion>                          -- l.10777
```

The `MinimalJutilaBackbone`-parametrized versions
(`jutila_conjecture_1973_unconditional` l.10011, `_all_m` l.10765) are the
substantive theorems; the `*_of_atoms` wrappers are the public interface.

Dirichlet GRH is **not** a premise: it is an imported theorem,
`grh_dirichlet := _root_.LFunction_ne_zero_of_half_lt_re` (l.6489), proved
in the external library grh-lean (Alpöge 2026) and made available here via
`import Main`; the human peer review of grh-lean itself is in progress.
The proof is therefore not contained in this file but in grh-lean; the
final theorem remains unconditional modulo `A` alone.

## 2. Architecture (3 layers)

```
GZMergeAtoms (6 fields = literature debt)
        |  minimalJutilaBackbone_of_atoms  (l.4878)
        v
MinimalJutilaBackbone : six-class mid-range bound
   gz_six_classes_mid_range : GRH -> forall j m, phi < m -> exists C>0, forall X Y,
      3<=X -> 10<=Y -> Y<=X -> primClassMoment j X Y m <= C·X·Y^m·(log X)^{2m^2-m+1}
        |  capstone trunk (sections J/K inlined)
        v
jutila_conjecture_1973_{unconditional, all_m}
   imprimitive lift (modulus q = |d|·r of conductor |d|, r >= 1 arbitrary),
   all X,Y regimes, all m>0
```

`phi = (1+sqrt 5)/2`. The case `m > phi` comes from the Gao-Zhao engine;
the extension `0 < m <= phi` is proved by Hölder interpolation between
the trivial count (`m = 0`) and the engine bound instantiated at
`m' = 2 > phi` (`jutila_prim_all_real_m_minimal`, `holder_interp_rpow`),
then between `m = 0` and `m = 1` for the imprimitive layer
(`imprim_small_m_of_m_one`, which takes the `m = 1` bound as a hypothesis
- no dedicated `m = 1` argument, in line with the qualitative strength of
Jutila 1973; the Armon exponent refinement is not used). Full proofs
inlined, not atoms.

## 3. The debt: 6 fields of `GZMergeAtoms` (l.4489-4527)

Each field is a classical analytic estimate, proved in the companion
manuscript from the published sources below (fields 1-3 additionally
use the paper's internal transport to the six classes, so they are not
the verbatim literature statements). Everything else is kernel-proved.

| # | Field | Literature source | Guard |
|---|-------|------------------|-------|
| 1 | `shifted_core1` | `ShiftedMoment1CoreBound` at sigma=1/2 (GZ Thm 1.1, transported to the 6 classes) | GRH -> |
| 2 | `shifted_unit3` | `ShiftedMoments3UnitBound` (2m-2,1,1) on [0,1] (GZ Thm 1.1, idem) | GRH -> |
| 3 | `shifted_tail3` | `ShiftedMoments3TailBound` on [1,X] (GZ Thm 1.1, idem) | GRH -> |
| 4 | `perron_unsmoothed` | Truncated Perron **pointwise**: `||W(Y)|| <= K·sqrt Y·(1+int_0^X ||L||/(1+t))` on `X^{1/25}<=Y<=X` (MV Thm 5.2 + GZ lem 4.2) | GRH -> |
| 5 | `perron_smoothed` | Smoothed pointwise Perron: `||S(Y)|| <= K·(1+int_0^X ||L||/(1+t))` (Mellin cut extended to X for piecewise-linear `gzPhiU`) | GRH -> |
| 6 | `edge_square` | `sum ||E(Y)||^2 <= C_1·X^{49/50}·Y` on `X^{1/25}<=Y<=X` (Heath-Brown 1995 Cor. 2, sieve) | **free** |

Notable properties:
- No unsmoothed "character-sum moment" statement survives among the
  atoms: the `(4m-2)` moment is **derived** by `perron_unsmoothed_moment`
  (l.4654) via the engine `lem42_engine_k2_of_unit_and_harper` at
  `m' = 2m-1`, with explicit logarithm exponent `2(2m-1)^2-(2m-1)+1`.
- `edge_square` is reduced further down in the same file:
  `edge_square_field_of_hb95` (SECTION I) connects the field to
  `HB95SieveHyp` - the atom already sits on its source sieve statement.
- The domain `X^{1/25} <= Y` absorbs the horizontal segments
  `(XY)^eps/sqrt Y <= 1` of the Perron truncation.

## 4. Regimes covered (audit without gaps)

| Zone | Treatment |
|------|-----------|
| `2 <= X < 3`, any `Y` | empty sum: no non-principal character mod `q <= 2` (units `(ZMod q)^x` Subsingleton), first discriminant `|d|=3` |
| `3 <= X`, `2 <= Y < 10` | `||S(Y)|| <= 9` absorbed into `C_m` (`log X >= log 3 > 1`) |
| `3 <= X`, `10 <= Y <= X` | trunk: `gz_six_classes_mid_range` (6 classes) |
| `Y < X^{1/25}` (edge) | `edge_moment_small_Y`: pointwise bound + cardinality |
| `X^{1/25} <= Y <= X` (edge) | Cauchy-Schwarz: `edge_square` + `perron_unsmoothed` + `smoothed_moment` at `m'=2m-1` (`edge_moment_of_diff_skeleton`) |
| `Y > X` | `PolyVinogradov.polya_vinogradov_primitive` (C=2, proved Gauss sums) + imprimitive lift |
| `m > phi` | full GZ engine |
| `0 < m <= phi` (incl. m=1) | Hölder between `m=0` (counting) and the bound at `m'=2>phi` (`jutila_prim_all_real_m_minimal`), then `m=0`<->`m=1` for the imprimitive layer; `JutilaSmallRealMoments` |

## 5. Inlined content (sections J/K, l.6489-10776)

- `grh_dirichlet` (alias to the GRH proved in grh-lean) + `import Main`
  (grh-lean library)
- `namespace KroneckerBridge` (30 decl.): complete classification of
  primitive quadratic characters (Hensel `2^a`, trichotomy, Jacobi)
- `namespace PolyVinogradov` (18 decl.): Gauss sums, primitive PV `C=2`
- `namespace ImprimitiveLiftCore` (6 decl.): `mertens_free_radical_sum_le_log`,
  sqfree divisor powers
- `JutilaImprimitiveClosure`, `JutilaClosureComplete.holder_interp_rpow`,
  `JutilaSmallRealMoments` (2 decl.)
- Capstone trunk `gz_mx` verbatim: `charSum_subst`, `modulusCanonContrib`,
  `gaozhao_high_moment_of_minimal`, `jutila_prim_all_ranges_minimal`,
  `jutila_prim_all_real_m_minimal`, `sum_modulusCanonContrib_bound`,
  `ImprimitiveQuadraticFamily`, `momentImprim`,
  `jutila_conjecture_1973_unconditional`; tail: `imprimFamily_card_le`,
  `jutila_imprim_m_le_half`, `jutila_conjecture_1973_all_m`
- Namespace fixes: `attribute [-instance] Classical.decEq` /
  `Classical.propDecidable` (l.46-47) - neutralizes instance pollution
  from the grh-lean library (`decide`/`fin_cases` on `(ZMod n)^x`)

## 6. Verification

Reproduction commands (self-contained Lake project, see README.md):

```
lake exe cache get          # mathlib prebuilt objects
lake build                  # builds GRH libs + the artifact target
lake env lean gz_merged.lean
```

Expected output: `EXIT=0`, 0 errors, style-only warnings (letI/unused
linters); `#print axioms` x12 -> `[propext, Classical.choice, Quot.sound]`;
`grep sorry/axiom`: 0 real occurrences.

The formal guarantee rests exclusively on the Lean 4 kernel and on human
review of the statement surface (~60 lines: `GZMergeAtoms`,
`ImprimitiveQuadraticFamily`, `momentImprim` and the final theorem).
During development, an external review of the interfaces and of the six
`GZMergeAtoms` fields led to restating `perron_unsmoothed` in pointwise
form and extending `perron_smoothed` to `Icc 0 X`.

## 7. Honest limitations

1. **This is not a complete Lean proof of Jutila**: it is a
   kernel-verified reduction to six classical analytic estimates,
   themselves proved in the companion manuscript from published
   literature (Gao-Zhao, Heath-Brown, Montgomery-Vaughan) - the file
   does not prove them.
2. `import Main`: compiles only inside the grh-compact project
   (grh-lean dependency for the real GRH), not portable on Mathlib alone.
3. `attribute [-instance]` at the top: if the file were imported by
   another one, the effect would propagate.
4. `perron_unsmoothed`/`perron_smoothed` remain fields (GRH-conditional
   literature): only their *form* was hardened (pointwise, `Icc 0 X`
   bounds), not their atom status.
5. The exact atom count is: **6** (structure `GZMergeAtoms`). GRH is not
   one of them (proved theorem).

## 8. Provenance

- Gao-Zhao: shifted-moment bound Thm 1.1 / Cor 1.2 (`shifted_*` engine +
  `lem42_engine` + Prop51 + Harper)
- Heath-Brown 1995, Cor. 2: `X^{49/50}` sieve (`edge_square` -> `HB95SieveHyp`)
- Montgomery-Vaughan Thm 5.2 + GZ lem 4.2: truncated/smoothed Perron
- Jutila 1973: final statement; the `m = 1` case is obtained at
  qualitative strength (any log exponent) by the same engine + Hölder.
  Armon's refinement (exponent 1, `Y >= X`) is not used in the Lean
  artifact, where `Y > X` is proved via the internal Polya-Vinogradov
  bound and `m = 1` by Hölder interpolation; it is used in the companion
  manuscript for the explicit exponents.
- Alpöge 2026 / grh-lean: Dirichlet GRH
  (`LFunction_ne_zero_of_half_lt_re`, proved in grh-lean, imported)

---

*File: `gz_merged.lean` (md5 `877a8bc6`)*

## v2.0.0 (2026-12-03) - supplementary sharp bricks

`gz_sharp_bricks.lean` formalizes the pure combinatorial/algebraic
backbone of the v2 sharp-exponent manuscript: monotone simplex FTC
identities, Abel telescoping / partial summation, ray decomposition
and mass identities, cluster-weight vector bounds, and the exponent
bookkeeping `(k+a)^2-(k+a))/2 = 2m^2-m` at `2m=k+a`, plus the
`A0(m)=4m^2-6m+1 <= 11/4 < 3` edge-saving arithmetic used in the
bootstrapped Holder interpolation (proof order (i)->(ii)).

Status (VPS kernel check, leanprover/lean4:v4.35.0):
- compiles exit 0;
- 5 specification `sorry`s remain: `monotone_simplex_ftc_identity`,
  `monotone_simplex_dyadic_hoelder_bound`,
  `shellD_indicator_cluster_identity`, `cluster_weight_indicator_bound`,
  `cluster_weight_vector_bound`;
- therefore it is a specification artifact enumerating the exact
  combinatorial statements used by the manuscript, NOT a finished
  kernel certificate of the sharp theorem. The v1 `gz_merged.lean`
  is unchanged and remains zero-sorry.


