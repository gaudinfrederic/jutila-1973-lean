/-
gz_merged.lean — fichier unifie `gz_*.lean` (Mathlib, namespace
`JutilaPV.GZMerge`), produit selon `merge/merge_plan.md`.

Contenu :
- SECTION 0 : `DirichletLNonvanishingRightOfHalf` (forme `Statements.lean`,
  premisse `χ ≠ 1 ∨ s ≠ 1` — version prouvee par `LFunction_ne_zero_of_half_lt_re`
  dans le projet grh-lean, Alpoge 2026), `charSum`, et les caracteres
  canoniques des 6 classes (`jacobiDirichletChar`, `chiNegFour`, `chiEight`,
  `chiNegEight`, `classCharF34`, `classCharF5`, `classCharF6`), copies verbatim
  de `JutilaPV.Oracle.KroneckerBridge`.
- SECTION A : backbone canonique (= capstone_new l.18-83) + couche inputs
  (`smoothedCharSum`, `edgeCharSum`, `smoothed/edgeClassTerm`,
  `smoothed/edgeClassMoment`, `GZMidRangeInputs`, `gz_six_classes_of_inputs`,
  `MinimalJutilaBackbone.ofGZ`).
- SECTION B : rampe de lissage `gzPhiU` (GzPhiU.lean).
- SECTION C : codage uniforme `classCharVal`/`classWTermOf`/`classWVal`/
  `classSVal`/`classEVal` + `classLHalfOf` (L au niveau naturel, σ = 1/2) +
  continuite en `t` + lemmes de scission.
- SECTION D : branche `Y < X^{1/25}` de `edge_moment` + kit Cauchy-Schwarz
  abstrait (`edge_moment_of_sq_and_higher_skeleton`,
  `edge_moment_of_diff_skeleton`, `edge_moment_of_inputs`).
- SECTION E : `GzLem42Bridge` inline (`gCorrUnitB`/`gCorrGZB`,
  `ShiftedMoments3TailBound`, `tail_moment_k2_of_shifted3`,
  `UnitIntervalMomentBound`, `lem42_engine_k2_of_unit_and_harper`).
- SECTION F : `GzUnitIntervalBridge` inline (`gCorrUnitU`/`gCorrGZU`,
  `ShiftedMoment1CoreBound`, `ShiftedMoments3UnitBound`,
  `unit_interval_moment_k2_of_harper`).
- SECTION G : `GZMergeAtoms`, structure des 6 hypotheses litterature
  residuelles (3 bornes de moments decales specialisees de `harper_loop_assembly`
  GZ Thm 1.1, `perron_unsmoothed` Perron tronque pointwise (MV 5.2 + GZ lem 4.2),
  `perron_smoothed` jointure Perron lisse tronquee a `X`,
  `edge_square` HB95 sieve + decomp Kronecker).
- SECTION H : assemblages — `smoothed_moment_field`, `edge_moment_field`,
  `gzMidRangeInputs_of_atoms`, `minimalJutilaBackbone_of_atoms`.

Zero `sorry`. Aucun import de `JutilaPV`.
-/

import Mathlib
import Main

/- Neutralisation locale des instances `Classical` imposees globalement
   par `Lib/General/LinearAlgebra/Base.lean` (projet grh-lean) : sans
   cela `decide`/`fin_cases` resolvent via `Classical.decEq`. -/
attribute [-instance] Classical.decEq
attribute [-instance] Classical.propDecidable

open scoped BigOperators
open Real Complex Finset

namespace JutilaPV.GZMerge

/-! ## SECTION 0 : GRH Dirichlet + caracteres canoniques -/

/-- Hypothese GRH Dirichlet (forme deployee `Statements.lean` du projet
    grh-lean) : `L(s,χ) ≠ 0` pour `Re s > 1/2`, la garde `χ ≠ 1 ∨ s ≠ 1`
    ecartant le pole `s = 1` du caractere principal. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Somme partielle `∑_{1 ≤ n ≤ ⌊Y⌋} χ(n)` (copie `JutilaPV.Basic.charSum`). -/
noncomputable def charSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q)

/-- Morphisme multiplicatif `(ZMod d₀)ˣ →* ℂˣ` induit par `n ↦ J(n | d₀)`
    (copie `KroneckerBridge.jacobiUnitsHom`). -/
noncomputable def jacobiUnitsHom (d₀ : ℕ) [NeZero d₀] : (ZMod d₀)ˣ →* ℂˣ where
  toFun u :=
    let v : ℤ := ((u : ZMod d₀).val : ℤ)
    have hcop : Nat.Coprime (u : ZMod d₀).val d₀ := ZMod.val_coe_unit_coprime u
    have hgcd : Int.gcd ((u : ZMod d₀).val : ℤ) (d₀ : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    have hne : jacobiSym v d₀ ≠ 0 := by
      intro h0; exact (jacobiSym.eq_zero_iff_not_coprime.mp h0) hgcd
    Units.mk0 (jacobiSym v d₀ : ℂ) (by exact_mod_cast hne)
  map_one' := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_one]
    rcases eq_or_ne d₀ 1 with rfl | hd1
    · simp [jacobiSym.one_right]
    · have h1 : (1 : ZMod d₀).val = 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne d₀, hd1⟩)
      simp [h1, jacobiSym.one_left]
  map_mul' u₁ u₂ := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0]
    norm_cast
    have hme : (((u₁ * u₂ : (ZMod d₀)ˣ) : ZMod d₀).val : ℤ) ≡
        (((u₁ : ZMod d₀).val : ℤ) * ((u₂ : ZMod d₀).val : ℤ)) [ZMOD d₀] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [jacobiSym.mod_left' hme, jacobiSym.mul_left]

/-- Le caractère de Dirichlet modulo `d₀` associé au symbole de Jacobi
    `J(· | d₀)` (copie `KroneckerBridge.jacobiDirichletChar`). -/
noncomputable def jacobiDirichletChar (d₀ : ℕ) [NeZero d₀] : DirichletCharacter ℂ d₀ :=
  MulChar.ofUnitHom (jacobiUnitsHom d₀)

@[simp]
theorem jacobiDirichletChar_apply_int (d₀ : ℕ) [NeZero d₀] (n : ℤ) :
    jacobiDirichletChar d₀ (n : ZMod d₀) = (jacobiSym n d₀ : ℂ) := by
  by_cases hu : IsUnit (n : ZMod d₀)
  · rcases hu with ⟨u, hu_eq⟩
    rw [← hu_eq, jacobiDirichletChar, MulChar.ofUnitHom_coe]
    change ((jacobiSym ((u : ZMod d₀).val : ℤ) d₀ : ℤ) : ℂ) = (jacobiSym n d₀ : ℂ)
    congr 1
    have hmod : (((u : ZMod d₀).val : ℤ) : ZMod d₀) = (n : ZMod d₀) := by
      rw [hu_eq.symm]; exact_mod_cast ZMod.natCast_zmod_val (u : ZMod d₀)
    rw [ZMod.intCast_eq_intCast_iff] at hmod
    exact jacobiSym.mod_left' hmod
  · rw [MulChar.map_nonunit _ hu]
    have hncop : ¬ IsCoprime n (d₀ : ℤ) := by
      intro hcop
      rcases hcop with ⟨a, b, hab⟩
      apply hu
      refine isUnit_iff_exists_inv'.2 ⟨(a : ZMod d₀), ?_⟩
      have hzd : (Int.cast (b * (d₀ : ℤ)) : ZMod d₀) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨b, mul_comm _ _⟩
      have hc : (Int.cast (a * n + b * (d₀ : ℤ)) : ZMod d₀) = Int.cast 1 :=
        congrArg Int.cast hab
      rwa [Int.cast_add, hzd, add_zero, Int.cast_mul, Int.cast_one] at hc
    have hz : jacobiSym n d₀ = 0 :=
      jacobiSym.eq_zero_iff_not_coprime.mpr (by
        intro hc; exact hncop (Int.isCoprime_iff_gcd_eq_one.mpr hc))
    simp [hz]

/-- Morphisme `(ZMod 4)ˣ →* ℂˣ` pour `χ_{-4}` (`1 ↦ 1`, `3 ↦ -1`). -/
def chiNegFourUnitsHom : (ZMod 4)ˣ →* ℂˣ where
  toFun u := if (u : ZMod 4) = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp (config := { decide := true })

/-- Le caractère primitif impair `χ_{-4}` modulo `4`. -/
noncomputable def chiNegFour : DirichletCharacter ℂ 4 :=
  MulChar.ofUnitHom chiNegFourUnitsHom

/-- Morphisme `(ZMod 8)ˣ →* ℂˣ` pour `χ_8` (`±1 ↦ 1`, `±3 ↦ -1`). -/
def chiEightUnitsHom : (ZMod 8)ˣ →* ℂˣ where
  toFun u := if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 7 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp (config := { decide := true })

/-- Le caractère primitif pair `χ_8` modulo `8`. -/
noncomputable def chiEight : DirichletCharacter ℂ 8 :=
  MulChar.ofUnitHom chiEightUnitsHom

/-- Morphisme `(ZMod 8)ˣ →* ℂˣ` pour `χ_{-8}` (`1, 3 ↦ 1`, `5, 7 ↦ -1`). -/
def chiNegEightUnitsHom : (ZMod 8)ˣ →* ℂˣ where
  toFun u := if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp (config := { decide := true })

/-- Le caractère primitif impair `χ_{-8}` modulo `8`. -/
noncomputable def chiNegEight : DirichletCharacter ℂ 8 :=
  MulChar.ofUnitHom chiNegEightUnitsHom

/-- Caractères `ℱ₃, ℱ₄` au niveau `4·d₀` : `χ_{-4} · J(·|d₀)` (copie
    `KroneckerBridge.classCharF34`). -/
noncomputable def classCharF34 (_ε : Bool) (d₀ : ℕ) [NeZero d₀] :
    DirichletCharacter ℂ (4 * d₀) :=
  chiNegFour.changeLevel (dvd_mul_right 4 d₀) *
    (jacobiDirichletChar d₀).changeLevel (dvd_mul_left d₀ 4)

/-- Caractère `ℱ₅` au niveau `8·d₀` : `χ_8 · J(·|d₀)` (copie
    `KroneckerBridge.classCharF5`). -/
noncomputable def classCharF5 (d₀ : ℕ) [NeZero d₀] : DirichletCharacter ℂ (8 * d₀) :=
  chiEight.changeLevel (dvd_mul_right 8 d₀) *
    (jacobiDirichletChar d₀).changeLevel (dvd_mul_left d₀ 8)

/-- Caractère `ℱ₆` au niveau `8·d₀` : `χ_{-8} · J(·|d₀)` (copie
    `KroneckerBridge.classCharF6`). -/
noncomputable def classCharF6 (d₀ : ℕ) [NeZero d₀] : DirichletCharacter ℂ (8 * d₀) :=
  chiNegEight.changeLevel (dvd_mul_right 8 d₀) *
    (jacobiDirichletChar d₀).changeLevel (dvd_mul_left d₀ 8)
/- ### SECTION: canonical backbone (capstone_new l.18-83) — INLINED ### -/

noncomputable def termClass0 (d₀ : ℕ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  ‖charSum (jacobiDirichletChar d₀) Y‖ ^ (2 * m)

noncomputable def termClass23 (d₀ : ℕ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖charSum (classCharF34 false d₀) Y‖ ^ (2 * m)

noncomputable def termClass4 (d₀ : ℕ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖charSum (classCharF5 d₀) Y‖ ^ (2 * m)

noncomputable def termClass5 (d₀ : ℕ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖charSum (classCharF6 d₀) Y‖ ^ (2 * m)

lemma termClass0_nonneg (d₀ : ℕ) (Y m : ℝ) : 0 ≤ termClass0 d₀ Y m := by
  unfold termClass0; split_ifs <;> positivity

lemma termClass23_nonneg (d₀ : ℕ) (Y m : ℝ) : 0 ≤ termClass23 d₀ Y m := by
  unfold termClass23; split_ifs <;> positivity

lemma termClass4_nonneg (d₀ : ℕ) (Y m : ℝ) : 0 ≤ termClass4 d₀ Y m := by
  unfold termClass4; split_ifs <;> positivity

lemma termClass5_nonneg (d₀ : ℕ) (Y m : ℝ) : 0 ≤ termClass5 d₀ Y m := by
  unfold termClass5; split_ifs <;> positivity

/-- Ensembles d'indices `d₀` des 6 familles concrètes `ℱ₁..ℱ₆` jusqu'à l'échelle `X`. -/
noncomputable def classSupport (j : Fin 6) (X : ℝ) : Finset ℕ :=
  match j.val with
  | 0 => (Icc 2 ⌊X⌋₊).filter (fun d₀ => d₀ % 4 = 1 ∧ Squarefree d₀)
  | 1 => (Icc 2 ⌊X⌋₊).filter (fun d₀ => d₀ % 4 = 3 ∧ Squarefree d₀)
  | 2 => (Icc 1 ⌊X / 4⌋₊).filter (fun d₀ => d₀ % 4 = 3 ∧ Squarefree d₀)
  | 3 => (Icc 1 ⌊X / 4⌋₊).filter (fun d₀ => d₀ % 4 = 1 ∧ Squarefree d₀)
  | 4 => (Icc 1 ⌊X / 8⌋₊).filter (fun d₀ => Odd d₀ ∧ Squarefree d₀)
  | _ => (Icc 1 ⌊X / 8⌋₊).filter (fun d₀ => Odd d₀ ∧ Squarefree d₀)

noncomputable def classTerm (j : Fin 6) (d₀ : ℕ) (Y m : ℝ) : ℝ :=
  match j.val with
  | 0 => termClass0 d₀ Y m
  | 1 => termClass0 d₀ Y m
  | 2 => termClass23 d₀ Y m
  | 3 => termClass23 d₀ Y m
  | 4 => termClass4 d₀ Y m
  | _ => termClass5 d₀ Y m

/-- Moment `2m` sur chacune des 6 familles concrètes `ℱ₁..ℱ₆`. -/
noncomputable def primClassMoment (j : Fin 6) (X Y m : ℝ) : ℝ :=
  ∑ d₀ ∈ classSupport j X, classTerm j d₀ Y m

/-- **Interface analytique irréductible minimale (1 seul champ)** :
    borne mid-range de Gao–Zhao étendue aux 6 classes (`ARBRE 1A`). -/
structure MinimalJutilaBackbone where
  gz_six_classes_mid_range :
    DirichletLNonvanishingRightOfHalf →
    ∀ (j : Fin 6) (m : ℝ), (1 + Real.sqrt 5) / 2 < m →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → 10 ≤ Y → Y ≤ X →
        primClassMoment j X Y m ≤ C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1)

/- ### SECTION: gz_backbone l.85-180 — sommes lissées/de bord (INLINED) ### -/

/-- Somme de caractères lissée `∑_{1 ≤ n ≤ ⌊Y⌋} χ(n) Φ(n/Y)`. -/
noncomputable def smoothedCharSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Φ : ℝ → ℝ) (Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (Φ (n / Y) : ℂ)

/-- Somme de bord `∑_{1 ≤ n ≤ ⌊Y⌋} χ(n) (1 - Φ(n/Y))`. -/
noncomputable def edgeCharSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Φ : ℝ → ℝ) (Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (1 - (Φ (n / Y) : ℂ))

/-- Décomposition pointwise : `charSum = smoothed + edge` (χ·Φ + χ·(1-Φ) = χ). -/
lemma charSum_eq_smoothed_add_edge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Φ : ℝ → ℝ) (Y : ℝ) :
    charSum χ Y = smoothedCharSum χ Φ Y + edgeCharSum χ Φ Y := by
  unfold charSum smoothedCharSum edgeCharSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_add, add_sub_cancel, mul_one]

/- ### SECTION: gz_backbone l.106-180 — termes/moments lissés+de bord (INLINED) ### -/

noncomputable def smoothedTermClass0 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  ‖smoothedCharSum (jacobiDirichletChar d₀) Φ Y‖ ^ (2 * m)

noncomputable def smoothedTermClass23 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖smoothedCharSum (classCharF34 false d₀) Φ Y‖ ^ (2 * m)

noncomputable def smoothedTermClass4 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖smoothedCharSum (classCharF5 d₀) Φ Y‖ ^ (2 * m)

noncomputable def smoothedTermClass5 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖smoothedCharSum (classCharF6 d₀) Φ Y‖ ^ (2 * m)

noncomputable def edgeTermClass0 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  ‖edgeCharSum (jacobiDirichletChar d₀) Φ Y‖ ^ (2 * m)

noncomputable def edgeTermClass23 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖edgeCharSum (classCharF34 false d₀) Φ Y‖ ^ (2 * m)

noncomputable def edgeTermClass4 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖edgeCharSum (classCharF5 d₀) Φ Y‖ ^ (2 * m)

noncomputable def edgeTermClass5 (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  if hd0 : d₀ = 0 then 0 else
  letI : NeZero d₀ := ⟨hd0⟩
  letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
  ‖edgeCharSum (classCharF6 d₀) Φ Y‖ ^ (2 * m)

/-- `smoothedClassTerm` : miroir exact du match de `classTerm`. -/
noncomputable def smoothedClassTerm (j : Fin 6) (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  match j.val with
  | 0 => smoothedTermClass0 d₀ Φ Y m
  | 1 => smoothedTermClass0 d₀ Φ Y m
  | 2 => smoothedTermClass23 d₀ Φ Y m
  | 3 => smoothedTermClass23 d₀ Φ Y m
  | 4 => smoothedTermClass4 d₀ Φ Y m
  | _ => smoothedTermClass5 d₀ Φ Y m

/-- `edgeClassTerm` : miroir exact du match de `classTerm`. -/
noncomputable def edgeClassTerm (j : Fin 6) (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) : ℝ :=
  match j.val with
  | 0 => edgeTermClass0 d₀ Φ Y m
  | 1 => edgeTermClass0 d₀ Φ Y m
  | 2 => edgeTermClass23 d₀ Φ Y m
  | 3 => edgeTermClass23 d₀ Φ Y m
  | 4 => edgeTermClass4 d₀ Φ Y m
  | _ => edgeTermClass5 d₀ Φ Y m

/-- Moment lissé : somme `Finset` sur `classSupport j X`. -/
noncomputable def smoothedClassMoment (j : Fin 6) (Φ : ℝ → ℝ) (X Y m : ℝ) : ℝ :=
  ∑ d₀ ∈ classSupport j X, smoothedClassTerm j d₀ Φ Y m

/-- Moment de bord : somme `Finset` sur `classSupport j X`. -/
noncomputable def edgeClassMoment (j : Fin 6) (Φ : ℝ → ℝ) (X Y m : ℝ) : ℝ :=
  ∑ d₀ ∈ classSupport j X, edgeClassTerm j d₀ Φ Y m

/- ### SECTION: gz_backbone l.182-207 — lemme `‖s+e‖^{2m}` (INLINED) ### -/

lemma norm_add_rpow_le {s e : ℂ} (m : ℝ) (hm : 0 < m) :
    ‖s + e‖ ^ (2 * m) ≤ 2 ^ (2 * m) * (‖s‖ ^ (2 * m) + ‖e‖ ^ (2 * m)) := by
  have h2m : 0 ≤ 2 * m := by linarith
  have hs : (0 : ℝ) ≤ ‖s‖ := norm_nonneg _
  have he : (0 : ℝ) ≤ ‖e‖ := norm_nonneg _
  have hadd : ‖s + e‖ ≤ ‖s‖ + ‖e‖ := norm_add_le _ _
  have hmax : ‖s‖ + ‖e‖ ≤ 2 * max ‖s‖ ‖e‖ := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hstep : ‖s + e‖ ^ (2 * m) ≤ (2 * max ‖s‖ ‖e‖) ^ (2 * m) :=
    Real.rpow_le_rpow (norm_nonneg _) (hadd.trans hmax) h2m
  have hmul : (2 * max ‖s‖ ‖e‖) ^ (2 * m) =
      2 ^ (2 * m) * (max ‖s‖ ‖e‖) ^ (2 * m) :=
    Real.mul_rpow (by norm_num) (le_max_of_le_left hs)
  have hmax' : (max ‖s‖ ‖e‖) ^ (2 * m) ≤ ‖s‖ ^ (2 * m) + ‖e‖ ^ (2 * m) := by
    rcases le_total ‖s‖ ‖e‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hs _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg he _)
  calc ‖s + e‖ ^ (2 * m) ≤ (2 * max ‖s‖ ‖e‖) ^ (2 * m) := hstep
    _ = 2 ^ (2 * m) * (max ‖s‖ ‖e‖) ^ (2 * m) := hmul
    _ ≤ 2 ^ (2 * m) * (‖s‖ ^ (2 * m) + ‖e‖ ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left hmax' (Real.rpow_nonneg (by norm_num) _)

/- ### SECTION: gz_backbone l.209-328 — bornes terme à terme (INLINED) ### -/

lemma termClass0_le_smoothed_edge (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) (hm : 0 < m) :
    termClass0 d₀ Y m ≤
      2 ^ (2 * m) * (smoothedTermClass0 d₀ Φ Y m + edgeTermClass0 d₀ Φ Y m) := by
  by_cases hd0 : d₀ = 0
  · have h0 : termClass0 d₀ Y m = 0 := by unfold termClass0; rw [dite_eq_left hd0]
    have h1 : smoothedTermClass0 d₀ Φ Y m = 0 := by
      unfold smoothedTermClass0; rw [dite_eq_left hd0]
    have h2 : edgeTermClass0 d₀ Φ Y m = 0 := by
      unfold edgeTermClass0; rw [dite_eq_left hd0]
    rw [h0, h1, h2]; positivity
  · letI : NeZero d₀ := ⟨hd0⟩
    have h0 : termClass0 d₀ Y m = ‖charSum (jacobiDirichletChar d₀) Y‖ ^ (2 * m) := by
      unfold termClass0; rw [dite_eq_right hd0]
    have h1 : smoothedTermClass0 d₀ Φ Y m =
        ‖smoothedCharSum (jacobiDirichletChar d₀) Φ Y‖ ^ (2 * m) := by
      unfold smoothedTermClass0; rw [dite_eq_right hd0]
    have h2 : edgeTermClass0 d₀ Φ Y m =
        ‖edgeCharSum (jacobiDirichletChar d₀) Φ Y‖ ^ (2 * m) := by
      unfold edgeTermClass0; rw [dite_eq_right hd0]
    rw [h0, h1, h2, charSum_eq_smoothed_add_edge (jacobiDirichletChar d₀) Φ Y]
    exact norm_add_rpow_le m hm

lemma termClass23_le_smoothed_edge (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) (hm : 0 < m) :
    termClass23 d₀ Y m ≤
      2 ^ (2 * m) * (smoothedTermClass23 d₀ Φ Y m + edgeTermClass23 d₀ Φ Y m) := by
  by_cases hd0 : d₀ = 0
  · have h0 : termClass23 d₀ Y m = 0 := by unfold termClass23; rw [dite_eq_left hd0]
    have h1 : smoothedTermClass23 d₀ Φ Y m = 0 := by
      unfold smoothedTermClass23; rw [dite_eq_left hd0]
    have h2 : edgeTermClass23 d₀ Φ Y m = 0 := by
      unfold edgeTermClass23; rw [dite_eq_left hd0]
    rw [h0, h1, h2]; positivity
  · letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    have h0 : termClass23 d₀ Y m = ‖charSum (classCharF34 false d₀) Y‖ ^ (2 * m) := by
      unfold termClass23; rw [dite_eq_right hd0]
    have h1 : smoothedTermClass23 d₀ Φ Y m =
        ‖smoothedCharSum (classCharF34 false d₀) Φ Y‖ ^ (2 * m) := by
      unfold smoothedTermClass23; rw [dite_eq_right hd0]
    have h2 : edgeTermClass23 d₀ Φ Y m =
        ‖edgeCharSum (classCharF34 false d₀) Φ Y‖ ^ (2 * m) := by
      unfold edgeTermClass23; rw [dite_eq_right hd0]
    rw [h0, h1, h2, charSum_eq_smoothed_add_edge (classCharF34 false d₀) Φ Y]
    exact norm_add_rpow_le m hm

lemma termClass4_le_smoothed_edge (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) (hm : 0 < m) :
    termClass4 d₀ Y m ≤
      2 ^ (2 * m) * (smoothedTermClass4 d₀ Φ Y m + edgeTermClass4 d₀ Φ Y m) := by
  by_cases hd0 : d₀ = 0
  · have h0 : termClass4 d₀ Y m = 0 := by unfold termClass4; rw [dite_eq_left hd0]
    have h1 : smoothedTermClass4 d₀ Φ Y m = 0 := by
      unfold smoothedTermClass4; rw [dite_eq_left hd0]
    have h2 : edgeTermClass4 d₀ Φ Y m = 0 := by
      unfold edgeTermClass4; rw [dite_eq_left hd0]
    rw [h0, h1, h2]; positivity
  · letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    have h0 : termClass4 d₀ Y m = ‖charSum (classCharF5 d₀) Y‖ ^ (2 * m) := by
      unfold termClass4; rw [dite_eq_right hd0]
    have h1 : smoothedTermClass4 d₀ Φ Y m =
        ‖smoothedCharSum (classCharF5 d₀) Φ Y‖ ^ (2 * m) := by
      unfold smoothedTermClass4; rw [dite_eq_right hd0]
    have h2 : edgeTermClass4 d₀ Φ Y m =
        ‖edgeCharSum (classCharF5 d₀) Φ Y‖ ^ (2 * m) := by
      unfold edgeTermClass4; rw [dite_eq_right hd0]
    rw [h0, h1, h2, charSum_eq_smoothed_add_edge (classCharF5 d₀) Φ Y]
    exact norm_add_rpow_le m hm

lemma termClass5_le_smoothed_edge (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ) (hm : 0 < m) :
    termClass5 d₀ Y m ≤
      2 ^ (2 * m) * (smoothedTermClass5 d₀ Φ Y m + edgeTermClass5 d₀ Φ Y m) := by
  by_cases hd0 : d₀ = 0
  · have h0 : termClass5 d₀ Y m = 0 := by unfold termClass5; rw [dite_eq_left hd0]
    have h1 : smoothedTermClass5 d₀ Φ Y m = 0 := by
      unfold smoothedTermClass5; rw [dite_eq_left hd0]
    have h2 : edgeTermClass5 d₀ Φ Y m = 0 := by
      unfold edgeTermClass5; rw [dite_eq_left hd0]
    rw [h0, h1, h2]; positivity
  · letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    have h0 : termClass5 d₀ Y m = ‖charSum (classCharF6 d₀) Y‖ ^ (2 * m) := by
      unfold termClass5; rw [dite_eq_right hd0]
    have h1 : smoothedTermClass5 d₀ Φ Y m =
        ‖smoothedCharSum (classCharF6 d₀) Φ Y‖ ^ (2 * m) := by
      unfold smoothedTermClass5; rw [dite_eq_right hd0]
    have h2 : edgeTermClass5 d₀ Φ Y m =
        ‖edgeCharSum (classCharF6 d₀) Φ Y‖ ^ (2 * m) := by
      unfold edgeTermClass5; rw [dite_eq_right hd0]
    rw [h0, h1, h2, charSum_eq_smoothed_add_edge (classCharF6 d₀) Φ Y]
    exact norm_add_rpow_le m hm

/-- Borne terme à terme, dispatch sur les 6 classes. -/
lemma classTerm_le_smoothed_edge (j : Fin 6) (d₀ : ℕ) (Φ : ℝ → ℝ) (Y m : ℝ)
    (hm : 0 < m) :
    classTerm j d₀ Y m ≤
      2 ^ (2 * m) * (smoothedClassTerm j d₀ Φ Y m + edgeClassTerm j d₀ Φ Y m) := by
  fin_cases j
  · exact termClass0_le_smoothed_edge d₀ Φ Y m hm
  · exact termClass0_le_smoothed_edge d₀ Φ Y m hm
  · exact termClass23_le_smoothed_edge d₀ Φ Y m hm
  · exact termClass23_le_smoothed_edge d₀ Φ Y m hm
  · exact termClass4_le_smoothed_edge d₀ Φ Y m hm
  · exact termClass5_le_smoothed_edge d₀ Φ Y m hm

/-- Sommation : `primClassMoment ≤ 2^{2m} (smoothed + edge)`. -/
lemma primClassMoment_le_smoothed_edge (j : Fin 6) (Φ : ℝ → ℝ) (X Y m : ℝ)
    (hm : 0 < m) :
    primClassMoment j X Y m ≤
      2 ^ (2 * m) * (smoothedClassMoment j Φ X Y m + edgeClassMoment j Φ X Y m) := by
  unfold primClassMoment smoothedClassMoment edgeClassMoment
  calc ∑ d₀ ∈ classSupport j X, classTerm j d₀ Y m
      ≤ ∑ d₀ ∈ classSupport j X,
          2 ^ (2 * m) * (smoothedClassTerm j d₀ Φ Y m + edgeClassTerm j d₀ Φ Y m) :=
        Finset.sum_le_sum fun d₀ _ => classTerm_le_smoothed_edge j d₀ Φ Y m hm
    _ = 2 ^ (2 * m) *
          (∑ d₀ ∈ classSupport j X, smoothedClassTerm j d₀ Φ Y m +
           ∑ d₀ ∈ classSupport j X, edgeClassTerm j d₀ Φ Y m) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]

/- ### SECTION: gz_backbone l.330-405 — inputs analytiques (INLINED) ### -/

/-- Inputs analytiques de la borne mid-range Gao–Zhao : une fonction de lissage
    `ΦU` (≈ 1 sous `1 - 1/U`, bornée par 1) et les deux bornes de moments. -/
structure GZMidRangeInputs where
  ΦU : ℝ → ℝ → ℝ
  hΦ_one : ∀ U ≥ 2, ∀ t ≤ 1 - 1 / U, ΦU U t = 1
  hΦ_bdd : ∀ U ≥ 2, ∀ t, |ΦU U t| ≤ 1
  edge_moment : DirichletLNonvanishingRightOfHalf →
    ∀ (j : Fin 6) (m : ℝ), (1 + Real.sqrt 5) / 2 < m →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → 10 ≤ Y → Y ≤ X →
        edgeClassMoment j (ΦU (X ^ (1 / 25 : ℝ))) X Y m ≤ C * X * Y ^ m
  smoothed_moment : DirichletLNonvanishingRightOfHalf →
    ∀ (j : Fin 6) (m : ℝ), (1 + Real.sqrt 5) / 2 < m →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → 10 ≤ Y → Y ≤ X →
        smoothedClassMoment j (ΦU (X ^ (1 / 25 : ℝ))) X Y m ≤
          C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1)

/-- **Théorème prouvé** : la borne mid-range 6 classes se déduit des inputs
    smoothed/edge, avec la constante `C := 2^{2m} (C_s + C_e / (log 3)^e)`,
    `e = 2m² - m + 1 > 0`. -/
theorem gz_six_classes_of_inputs (I : GZMidRangeInputs) :
    DirichletLNonvanishingRightOfHalf →
    ∀ (j : Fin 6) (m : ℝ), (1 + Real.sqrt 5) / 2 < m →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → 10 ≤ Y → Y ≤ X →
        primClassMoment j X Y m ≤ C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
  intro hGRH j m hm
  have hm_pos : 0 < m := by
    have hsqrt : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    linarith
  obtain ⟨Cs, hCs_pos, hCs⟩ := I.smoothed_moment hGRH j m hm
  obtain ⟨Ce, hCe_pos, hCe⟩ := I.edge_moment hGRH j m hm
  have he_pos : (0 : ℝ) < 2 * m ^ 2 - m + 1 := by
    nlinarith [sq_nonneg (4 * m - 1), sq_nonneg (m - 1 / 4)]
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3e : (0 : ℝ) < (Real.log 3) ^ (2 * m ^ 2 - m + 1) :=
    Real.rpow_pos_of_pos hlog3 _
  refine ⟨2 ^ (2 * m) * (Cs + Ce / (Real.log 3) ^ (2 * m ^ 2 - m + 1)), ?_, ?_⟩
  · have h1 : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < Ce / (Real.log 3) ^ (2 * m ^ 2 - m + 1) :=
      div_pos hCe_pos hlog3e
    exact mul_pos h1 (add_pos hCs_pos h2)
  · intro X Y hX hY hYX
    have hXpos : (0 : ℝ) < X := by linarith
    have hlogX : Real.log 3 ≤ Real.log X :=
      (Real.log_le_log_iff (by norm_num) hXpos).mpr hX
    have hfactor : (1 : ℝ) ≤
        (Real.log X) ^ (2 * m ^ 2 - m + 1) / (Real.log 3) ^ (2 * m ^ 2 - m + 1) := by
      rw [one_le_div hlog3e]
      exact Real.rpow_le_rpow (le_of_lt hlog3) hlogX (le_of_lt he_pos)
    have hCeXY : (0 : ℝ) ≤ Ce * X * Y ^ m :=
      mul_nonneg (mul_nonneg (le_of_lt hCe_pos) (by linarith))
        (Real.rpow_nonneg (by linarith) _)
    have hedge : Ce * X * Y ^ m ≤ Ce * X * Y ^ m *
        ((Real.log X) ^ (2 * m ^ 2 - m + 1) / (Real.log 3) ^ (2 * m ^ 2 - m + 1)) := by
      conv_lhs => rw [← mul_one (Ce * X * Y ^ m)]
      exact mul_le_mul_of_nonneg_left hfactor hCeXY
    have hprim := primClassMoment_le_smoothed_edge j (I.ΦU (X ^ (1 / 25 : ℝ))) X Y m hm_pos
    have hsm := hCs X Y hX hY hYX
    have hed := hCe X Y hX hY hYX
    calc primClassMoment j X Y m
        ≤ 2 ^ (2 * m) * (smoothedClassMoment j (I.ΦU (X ^ (1 / 25 : ℝ))) X Y m +
              edgeClassMoment j (I.ΦU (X ^ (1 / 25 : ℝ))) X Y m) := hprim
      _ ≤ 2 ^ (2 * m) * (Cs * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) +
              Ce * X * Y ^ m *
                ((Real.log X) ^ (2 * m ^ 2 - m + 1) / (Real.log 3) ^ (2 * m ^ 2 - m + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add hsm (hed.trans hedge))
            (Real.rpow_nonneg (by norm_num) _)
      _ = 2 ^ (2 * m) * (Cs + Ce / (Real.log 3) ^ (2 * m ^ 2 - m + 1)) * X * Y ^ m *
            (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
          have h3ne : (Real.log 3) ^ (2 * m ^ 2 - m + 1) ≠ 0 := ne_of_gt hlog3e
          field_simp

/-- Instanciation du backbone minimal à partir des inputs Gao–Zhao. -/
theorem MinimalJutilaBackbone.ofGZ (I : GZMidRangeInputs) : MinimalJutilaBackbone where
  gz_six_classes_mid_range := gz_six_classes_of_inputs I

#print axioms gz_six_classes_of_inputs
#print axioms MinimalJutilaBackbone.ofGZ

/- ### MANIFESTE : sources inlinées (merge terminé, toutes sections présentes)
   capstone_new trunk (SECTION J) : charSum_subst, modulusCanonContrib family,
    gaozhao_high_moment_of_minimal, jutila_prim_all_ranges_minimal,
    jutila_prim_all_real_m_minimal, classTerm_bounds,
    primClassMoment_all_Y_all_m, sum_modulusCanonContrib_bound,
    ImprimitiveQuadraticFamily, momentImprim, nat_floor_div_eq,
    sum_divisors_sqfree_rpow, jutila_conjecture_1973_unconditional
    (`card_filter_Icc_le_top` et `classSupport_card_le` NON recopiees -
    equivalents deja presents en `edge_card_filter_Icc_le` /
    `classSupport_card_le_edge`).
   gz_mx tail (SECTION K) : imprimFamily_card_le, momentImprim_m_le_one_of_m_one,
    jutila_imprim_m_le_half, jutila_conjecture_1973_all_m + wrappers
    `jutila_1973_*_of_atoms`.
   gz_edge : renames `smoothedCharSum` → `edgeWeightedCharSum`,
    `classSupport_card_le` → `classSupport_card_le_floor`.
   gz_six_a : chi evals, gz19, gz20, gzA, gzRho CANONIQUE, gzCoeff, gzD,
    gzL2, gzLocalFactor, gzP, GZ21Atoms, gz22, GZ22Atoms.
   gz_six_b : gz23-gz26, zetaDeprivedTwo, gzPrimesDvd, gzEulerComplement,
    gzLFunctionDeprivedTwo, GZSixBAtoms.
   gz_smooth_a : opens LOCAUX dans `section SmoothA` (`open Set` non hissé).
   gz_smooth_b : wcharSum, wtermClass*, classL*, validSmoothing, gzEta
    CANONIQUE 1/100, gzExponent, GZLem42 [hb95_sieve], GZThm13, GZProp51,
    gz15-gz18.
   gz_weak_a : rename `gzEta` → `gzEtaClass` ; GZMunschInput.
   gz_weak_b : rename `gzEta` → `gzEtaAQ` ; `section WeakB`.
   v3 GREEN : GZMasterAtoms (DirichletLNonvanishingRightOfHalf = abbrev du
    `_root_` pour defeq), GzEdgeHb95Adapter, GzMunschAdapter,
    GzMiscAdapters, GzPhiU, Prop51Zone1AndGap, EdgeBranch, EdgeKronecker,
    SixClassesKronecker, GzEulerWire, GZLiteratureResidual,
    GzLindelofFromMunsch, GzPolyaVinogradov, GzPolyaVinogradovAll,
    GzLem42Bridge, GzUnitIntervalBridge. ### -/

/- ### SECTION: edge_moment — cas `Y < X^{1/25}` (au plus UN terme de bord) ### -/

/-- `|Φ| ≤ 1` ⇒ chaque terme `χ(n)·(1 - Φ(n/Y))` de `edgeCharSum` a norme ≤ 2. -/
lemma edgeSummand_norm_le_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Φ : ℝ → ℝ} (hΦ : ∀ t : ℝ, |Φ t| ≤ 1) (n : ℕ) (Y : ℝ) :
    ‖χ (n : ZMod q) * (1 - (Φ ((n : ℝ) / Y) : ℂ))‖ ≤ 2 := by
  have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have hw : ‖(1 : ℂ) - (Φ ((n : ℝ) / Y) : ℂ)‖ ≤ 2 := by
    have h1 := norm_sub_le (1 : ℂ) (Φ ((n : ℝ) / Y) : ℂ)
    rw [norm_one, Complex.norm_real] at h1
    have hΦ' : ‖Φ ((n : ℝ) / Y)‖ ≤ 1 := hΦ _
    linarith
  calc ‖χ (n : ZMod q) * (1 - (Φ ((n : ℝ) / Y) : ℂ))‖
      = ‖χ (n : ZMod q)‖ * ‖(1 : ℂ) - (Φ ((n : ℝ) / Y) : ℂ)‖ := norm_mul _ _
    _ ≤ 1 * 2 := mul_le_mul hχ hw (norm_nonneg _) (by norm_num)
    _ = 2 := by norm_num

/-- Sous `Y < U` (avec `U ≥ 2`), `ΦU U = 1` sur `t ≤ 1 - 1/U` annule tous les
    termes `n < ⌊Y⌋₊` (car `n ≤ Y - 1 < Y - Y/U`, donc `n/Y ≤ 1 - 1/U`), et le
    terme `n = 0` est aussi nul (`ΦU U 0 = 1`). Il reste au plus le terme
    `n = ⌊Y⌋₊` : `‖edgeCharSum χ (ΦU U) Y‖ ≤ 2`. -/
lemma edgeCharSum_norm_le_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ΦU : ℝ → ℝ → ℝ)
    (hΦ_one : ∀ U ≥ 2, ∀ t ≤ 1 - 1 / U, ΦU U t = 1)
    (hΦ_bdd : ∀ U ≥ 2, ∀ t, |ΦU U t| ≤ 1)
    {U Y : ℝ} (hU : 2 ≤ U) (hYU : Y < U) (hY0 : 0 ≤ Y) :
    ‖edgeCharSum χ (ΦU U) Y‖ ≤ 2 := by
  have hUpos : (0:ℝ) < U := by linarith
  unfold edgeCharSum
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
      χ (n : ZMod q) * (1 - (ΦU U ((n : ℝ) / Y) : ℂ))) =
      χ (⌊Y⌋₊ : ZMod q) * (1 - (ΦU U ((⌊Y⌋₊ : ℝ) / Y) : ℂ)) := by
    refine Finset.sum_eq_single ⌊Y⌋₊ ?_ ?_
    · intro n hn hne
      have hnI := Finset.mem_Icc.mp hn
      have hnlt : n < ⌊Y⌋₊ := lt_of_le_of_ne hnI.2 hne
      have hnfloor : n + 1 ≤ ⌊Y⌋₊ := hnlt
      have hn1 : (n : ℝ) + 1 ≤ Y := by
        have h := (Nat.le_floor_iff hY0).mp hnfloor
        push_cast at h
        linarith
      have hYpos : (0:ℝ) < Y := by
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnY : (n : ℝ) / Y ≤ 1 - 1 / U := by
        rw [div_le_iff₀ hYpos]
        have hYU1 : Y / U ≤ 1 := by rw [div_le_one hUpos]; linarith
        have h2 : (n:ℝ) ≤ Y - Y / U := by linarith
        have h3 : Y - Y / U = (1 - 1 / U) * Y := by
          rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
        linarith
      rw [hΦ_one U hU _ hnY]; simp
    · intro hmem
      have h0 : ⌊Y⌋₊ = 0 := by
        by_contra hc
        exact hmem (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      have h0le : (0:ℝ) ≤ 1 - 1 / U := by
        have h1U : (1:ℝ) / U ≤ 1 := by rw [div_le_one hUpos]; linarith
        linarith
      simp [h0, hΦ_one U hU 0 h0le]
  rw [hsum]
  exact edgeSummand_norm_le_two χ (hΦ_bdd U hU) ⌊Y⌋₊ Y

/-- `‖edgeCharSum χ (ΦU U) Y‖^{2m} ≤ 2^{2m}` pour tout caractère, sous `Y < U`. -/
lemma edgeNorm_rpow_le_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ΦU : ℝ → ℝ → ℝ)
    (hΦ_one : ∀ U ≥ 2, ∀ t ≤ 1 - 1 / U, ΦU U t = 1)
    (hΦ_bdd : ∀ U ≥ 2, ∀ t, |ΦU U t| ≤ 1)
    {U Y m : ℝ} (hU : 2 ≤ U) (hYU : Y < U) (hY0 : 0 ≤ Y) (hm : 0 ≤ m) :
    ‖edgeCharSum χ (ΦU U) Y‖ ^ (2 * m) ≤ (2:ℝ) ^ (2 * m) :=
  Real.rpow_le_rpow (norm_nonneg _)
    (edgeCharSum_norm_le_two χ ΦU hΦ_one hΦ_bdd hU hYU hY0) (by linarith)

/-- Borne terme à terme, dispatch sur les 6 classes : chaque
    `edgeClassTerm` est `0` (si `d₀ = 0`) ou une puissance `≤ 2^{2m}`. -/
lemma edgeClassTerm_le_two_pow (ΦU : ℝ → ℝ → ℝ)
    (hΦ_one : ∀ U ≥ 2, ∀ t ≤ 1 - 1 / U, ΦU U t = 1)
    (hΦ_bdd : ∀ U ≥ 2, ∀ t, |ΦU U t| ≤ 1)
    {U Y m : ℝ} (hU : 2 ≤ U) (hYU : Y < U) (hY0 : 0 ≤ Y) (hm : 0 ≤ m)
    (j : Fin 6) (d₀ : ℕ) :
    edgeClassTerm j d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m) := by
  have hz : (0:ℝ) ≤ (2:ℝ) ^ (2 * m) := Real.rpow_nonneg (by norm_num) _
  fin_cases j
  · show edgeTermClass0 d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m)
    by_cases hd0 : d₀ = 0
    · have h : edgeTermClass0 d₀ (ΦU U) Y m = 0 := by
        unfold edgeTermClass0; rw [dite_eq_left hd0]
      rw [h]; exact hz
    · letI : NeZero d₀ := ⟨hd0⟩
      have h : edgeTermClass0 d₀ (ΦU U) Y m =
          ‖edgeCharSum (jacobiDirichletChar d₀) (ΦU U) Y‖ ^ (2 * m) := by
        unfold edgeTermClass0; rw [dite_eq_right hd0]
      rw [h]; exact edgeNorm_rpow_le_two _ ΦU hΦ_one hΦ_bdd hU hYU hY0 hm
  · show edgeTermClass0 d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m)
    by_cases hd0 : d₀ = 0
    · have h : edgeTermClass0 d₀ (ΦU U) Y m = 0 := by
        unfold edgeTermClass0; rw [dite_eq_left hd0]
      rw [h]; exact hz
    · letI : NeZero d₀ := ⟨hd0⟩
      have h : edgeTermClass0 d₀ (ΦU U) Y m =
          ‖edgeCharSum (jacobiDirichletChar d₀) (ΦU U) Y‖ ^ (2 * m) := by
        unfold edgeTermClass0; rw [dite_eq_right hd0]
      rw [h]; exact edgeNorm_rpow_le_two _ ΦU hΦ_one hΦ_bdd hU hYU hY0 hm
  · show edgeTermClass23 d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m)
    by_cases hd0 : d₀ = 0
    · have h : edgeTermClass23 d₀ (ΦU U) Y m = 0 := by
        unfold edgeTermClass23; rw [dite_eq_left hd0]
      rw [h]; exact hz
    · letI : NeZero d₀ := ⟨hd0⟩
      letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      have h : edgeTermClass23 d₀ (ΦU U) Y m =
          ‖edgeCharSum (classCharF34 false d₀) (ΦU U) Y‖ ^ (2 * m) := by
        unfold edgeTermClass23; rw [dite_eq_right hd0]
      rw [h]; exact edgeNorm_rpow_le_two _ ΦU hΦ_one hΦ_bdd hU hYU hY0 hm
  · show edgeTermClass23 d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m)
    by_cases hd0 : d₀ = 0
    · have h : edgeTermClass23 d₀ (ΦU U) Y m = 0 := by
        unfold edgeTermClass23; rw [dite_eq_left hd0]
      rw [h]; exact hz
    · letI : NeZero d₀ := ⟨hd0⟩
      letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      have h : edgeTermClass23 d₀ (ΦU U) Y m =
          ‖edgeCharSum (classCharF34 false d₀) (ΦU U) Y‖ ^ (2 * m) := by
        unfold edgeTermClass23; rw [dite_eq_right hd0]
      rw [h]; exact edgeNorm_rpow_le_two _ ΦU hΦ_one hΦ_bdd hU hYU hY0 hm
  · show edgeTermClass4 d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m)
    by_cases hd0 : d₀ = 0
    · have h : edgeTermClass4 d₀ (ΦU U) Y m = 0 := by
        unfold edgeTermClass4; rw [dite_eq_left hd0]
      rw [h]; exact hz
    · letI : NeZero d₀ := ⟨hd0⟩
      letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      have h : edgeTermClass4 d₀ (ΦU U) Y m =
          ‖edgeCharSum (classCharF5 d₀) (ΦU U) Y‖ ^ (2 * m) := by
        unfold edgeTermClass4; rw [dite_eq_right hd0]
      rw [h]; exact edgeNorm_rpow_le_two _ ΦU hΦ_one hΦ_bdd hU hYU hY0 hm
  · show edgeTermClass5 d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m)
    by_cases hd0 : d₀ = 0
    · have h : edgeTermClass5 d₀ (ΦU U) Y m = 0 := by
        unfold edgeTermClass5; rw [dite_eq_left hd0]
      rw [h]; exact hz
    · letI : NeZero d₀ := ⟨hd0⟩
      letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      have h : edgeTermClass5 d₀ (ΦU U) Y m =
          ‖edgeCharSum (classCharF6 d₀) (ΦU U) Y‖ ^ (2 * m) := by
        unfold edgeTermClass5; rw [dite_eq_right hd0]
      rw [h]; exact edgeNorm_rpow_le_two _ ΦU hΦ_one hΦ_bdd hU hYU hY0 hm

/-- `card` d'un filtre sur `Icc a b` borne par `b` dès que `1 ≤ a`
    (copie du lemme `card_filter_Icc_le_top` de `capstone_new`, renommée pour
    éviter la collision au merge). -/
lemma edge_card_filter_Icc_le {a b : ℕ} (ha : 1 ≤ a) (p : ℕ → Prop)
    [DecidablePred p] : ((Icc a b).filter p).card ≤ b := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]; omega

/-- Borne `(classSupport j X).card ≤ X` (copie de `classSupport_card_le` de
    `capstone_new`, renommée pour éviter la collision au merge). -/
lemma classSupport_card_le_edge (j : Fin 6) {X : ℝ} (hX : 3 ≤ X) :
    ((classSupport j X).card : ℝ) ≤ X := by
  have hX0 : 0 ≤ X := by linarith
  fin_cases j <;> unfold classSupport <;> dsimp only
  · exact (Nat.cast_le.mpr (edge_card_filter_Icc_le (by omega) _)).trans
      (Nat.floor_le hX0)
  · exact (Nat.cast_le.mpr (edge_card_filter_Icc_le (by omega) _)).trans
      (Nat.floor_le hX0)
  · exact (Nat.cast_le.mpr (edge_card_filter_Icc_le (by omega) _)).trans
      ((Nat.floor_le (by positivity)).trans (by linarith))
  · exact (Nat.cast_le.mpr (edge_card_filter_Icc_le (by omega) _)).trans
      ((Nat.floor_le (by positivity)).trans (by linarith))
  · exact (Nat.cast_le.mpr (edge_card_filter_Icc_le (by omega) _)).trans
      ((Nat.floor_le (by positivity)).trans (by linarith))
  · exact (Nat.cast_le.mpr (edge_card_filter_Icc_le (by omega) _)).trans
      ((Nat.floor_le (by positivity)).trans (by linarith))

/-- **Cas `Y < X^{1/25}` de `edge_moment`** : sous `Y < U := X^{1/25}`, au plus
    un terme de `edgeCharSum` survit (`ΦU U = 1` sous `1 - 1/U`), d'où
    `edgeClassMoment ≤ card · 2^{2m} ≤ X·4^m ≤ X·Y^m` (car `Y ≥ 10 ≥ 4` et
    `m > 0`). La constante `C = 1` convient. Sert à clore la branche
    `Y < X^{1/25}` du champ `GZMidRangeInputs.edge_moment`. -/
theorem edge_moment_small_Y (ΦU : ℝ → ℝ → ℝ)
    (hΦ_one : ∀ U ≥ 2, ∀ t ≤ 1 - 1 / U, ΦU U t = 1)
    (hΦ_bdd : ∀ U ≥ 2, ∀ t, |ΦU U t| ≤ 1)
    (j : Fin 6) (m : ℝ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → 10 ≤ Y →
      Y < X ^ (1 / 25 : ℝ) →
      edgeClassMoment j (ΦU (X ^ (1 / 25 : ℝ))) X Y m ≤ C * X * Y ^ m := by
  refine ⟨1, one_pos, ?_⟩
  intro X Y hX hY hYU
  set U := X ^ (1 / 25 : ℝ) with hUdef
  have hY0 : (0:ℝ) ≤ Y := by linarith
  have hU : (2:ℝ) ≤ U := by linarith
  have hterm : ∀ d₀ ∈ classSupport j X,
      edgeClassTerm j d₀ (ΦU U) Y m ≤ (2:ℝ) ^ (2 * m) :=
    fun d₀ _ => edgeClassTerm_le_two_pow ΦU hΦ_one hΦ_bdd hU hYU hY0
      (le_of_lt hm) j d₀
  have hstep : edgeClassMoment j (ΦU U) X Y m ≤ X * (2:ℝ) ^ (2 * m) := by
    unfold edgeClassMoment
    calc ∑ d₀ ∈ classSupport j X, edgeClassTerm j d₀ (ΦU U) Y m
        ≤ (classSupport j X).card • ((2:ℝ) ^ (2 * m)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((classSupport j X).card : ℝ) * ((2:ℝ) ^ (2 * m)) := nsmul_eq_mul _ _
      _ ≤ X * ((2:ℝ) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_right (classSupport_card_le_edge j hX)
            (Real.rpow_nonneg (by norm_num) _)
  have h4 : (2:ℝ) ^ (2 * m) = (4:ℝ) ^ m := by
    rw [Real.rpow_mul (by norm_num)]
    congr 1
    rw [Real.rpow_two]; norm_num
  have hYm : (4:ℝ) ^ m ≤ Y ^ m :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (le_of_lt hm)
  calc edgeClassMoment j (ΦU U) X Y m
      ≤ X * (2:ℝ) ^ (2 * m) := hstep
    _ = X * (4:ℝ) ^ m := by rw [h4]
    _ ≤ X * Y ^ m := mul_le_mul_of_nonneg_left hYm (by linarith)
    _ = 1 * X * Y ^ m := by rw [one_mul]

#print axioms edge_moment_small_Y

/- ### SECTION: edge_moment - assemblage abstrait (grande plage `X^{1/25} ≤ Y`)
   Corps de preuve recopies depuis `merge/v3/GzMiscAdapters.lean` et
   `merge/v3/GzEdgeMomentAssembly.lean` (VERTS, meme Mathlib), renommes
   `*_skeleton` pour eviter les collisions au merge. -/

/- Univers unique `u` partage par tous les `ι` de la section : deux occurrences
   `{ι : Type*}` dans une meme declaration (hypothese `hsm` + conclusion)
   deviendraient des parametres d'univers distincts et ne pourraient plus
   s'unifier entre eux. -/
universe u

/-- `(log X)^β * X^(-α)` est uniformement borne sur `X ≥ 1`
    (copie de `log_rpow_mul_rpow_neg_le`, renommee). -/
lemma log_rpow_mul_rpow_neg_le_skeleton {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X → (Real.log X) ^ β * X ^ (-α) ≤ C := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · refine ⟨1, zero_lt_one, fun X hX => ?_⟩
    rw [Real.rpow_zero, one_mul]
    calc X ^ (-α) ≤ X ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ = 1 := Real.rpow_zero X
  · refine ⟨(β / α) ^ β, by positivity, fun X hX => ?_⟩
    have hXpos : 0 < X := by linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (α / β))
    rw [Real.log_rpow hXpos] at hlog
    have hlog_le : Real.log X ≤ (β / α) * X ^ (α / β) := by
      have h1 : (α / β) * Real.log X ≤ X ^ (α / β) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hβpos hα).le
      have hlhs : (β / α) * ((α / β) * Real.log X) = Real.log X := by
        calc (β / α) * ((α / β) * Real.log X)
            = (β * (α / α)) / β * Real.log X := by ring
          _ = (β * 1) / β * Real.log X := by rw [div_self hα.ne']
          _ = 1 * Real.log X := by rw [mul_one, div_self hβpos.ne']
          _ = Real.log X := one_mul _
      linarith
    have hpow : (Real.log X) ^ β ≤ (β / α) ^ β * X ^ α := by
      calc (Real.log X) ^ β
          ≤ ((β / α) * X ^ (α / β)) ^ β :=
            Real.rpow_le_rpow (Real.log_nonneg hX) hlog_le hβpos.le
        _ = (β / α) ^ β * (X ^ (α / β)) ^ β :=
            Real.mul_rpow (div_pos hβpos hα).le (Real.rpow_nonneg hXpos.le _)
        _ = (β / α) ^ β * X ^ α := by
            rw [← Real.rpow_mul hXpos.le, div_mul_cancel₀ α hβpos.ne']
    calc (Real.log X) ^ β * X ^ (-α)
        ≤ ((β / α) ^ β * X ^ α) * X ^ (-α) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hXpos.le _)
      _ = (β / α) ^ β * (X ^ α * X ^ (-α)) := by ring
      _ = (β / α) ^ β := by
          rw [← Real.rpow_add hXpos, show α + -α = 0 by ring, Real.rpow_zero, mul_one]

/-- Inégalité élémentaire `(a + b)^p ≤ 2^p * (a^p + b^p)` pour `a, b, p ≥ 0`
    (copie de `add_rpow_le_two_rpow_mul`, renommee). -/
lemma add_rpow_le_two_rpow_mul_skeleton {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow (by norm_num) hb
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha p))
            (Real.rpow_nonneg (by norm_num) p)
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow (by norm_num) ha
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb p))
            (Real.rpow_nonneg (by norm_num) p)

/-- Cœur Cauchy-Schwarz pour `edge_moment` (copie de
    `edge_moment_of_sq_and_higher`, renommee) : à partir de
    `∑ ‖E‖² ≤ C1 * X^(1 - δ) * Y` et `∑ ‖E‖^(4m - 2) ≤ C2 * X * Y^(2m - 1) * (log X)^e`,
    on obtient `∑ ‖E‖^(2m) ≤ C * X * Y^m` uniformément pour `X ≥ 1, Y > 0`. -/
theorem edge_moment_of_sq_and_higher_skeleton {m δ e C1 C2 : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (he : 0 ≤ e) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    ∃ C > 0, ∀ {ι : Type u} (X Y : ℝ) (D : Finset ι) (E : ι → ℂ),
      1 ≤ X → 0 < Y →
      (∑ d ∈ D, ‖E d‖ ^ 2) ≤ C1 * X ^ (1 - δ) * Y →
      (∑ d ∈ D, ‖E d‖ ^ (4 * m - 2)) ≤ C2 * X * Y ^ (2 * m - 1) * (Real.log X) ^ e →
      (∑ d ∈ D, ‖E d‖ ^ (2 * m)) ≤ C * X * Y ^ m := by
  obtain ⟨Clog, hClog, hlog_bound⟩ := log_rpow_mul_rpow_neg_le_skeleton hδ he
  refine ⟨Real.sqrt (C1 * C2 * Clog), Real.sqrt_pos.mpr (by positivity),
    fun X Y D E hX hY hsq hhigh => ?_⟩
  have hXpos : 0 < X := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D (fun d => ‖E d‖) (fun d => ‖E d‖ ^ (2 * m - 1))
  have hmul_eq : ∀ d ∈ D, ‖E d‖ * ‖E d‖ ^ (2 * m - 1) = ‖E d‖ ^ (2 * m) := by
    intro d _
    by_cases h0 : ‖E d‖ = 0
    · rw [h0, zero_mul, Real.zero_rpow (by linarith)]
    · have hpos : 0 < ‖E d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [show ‖E d‖ ^ (2 * m) = ‖E d‖ ^ (1 + (2 * m - 1)) by congr 1; ring,
        Real.rpow_add hpos, Real.rpow_one]
  have hsq_eq : ∀ d ∈ D, (‖E d‖ ^ (2 * m - 1)) ^ 2 = ‖E d‖ ^ (4 * m - 2) := by
    intro d _
    rw [← Real.rpow_natCast (‖E d‖ ^ (2 * m - 1)) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hmul_eq, Finset.sum_congr rfl hsq_eq] at hcs
  have hprod_sum : (∑ d ∈ D, ‖E d‖ ^ 2) * (∑ d ∈ D, ‖E d‖ ^ (4 * m - 2)) ≤
      (C1 * X ^ (1 - δ) * Y) * (C2 * X * Y ^ (2 * m - 1) * (Real.log X) ^ e) :=
    mul_le_mul hsq hhigh
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  have hXcomb : X ^ (1 - δ) * X = X ^ 2 * X ^ (-δ) := by
    calc X ^ (1 - δ) * X = X ^ (1 - δ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ (2 + -δ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
      _ = X ^ (2 : ℝ) * X ^ (-δ) := Real.rpow_add hXpos 2 (-δ)
      _ = X ^ 2 * X ^ (-δ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hYcomb : Y * Y ^ (2 * m - 1) = (Y ^ m) ^ 2 := by
    calc Y * Y ^ (2 * m - 1) = Y ^ (1 : ℝ) * Y ^ (2 * m - 1) := by rw [Real.rpow_one]
      _ = Y ^ (m * ((2 : ℕ) : ℝ)) := by rw [← Real.rpow_add hY]; congr 1; push_cast; ring
      _ = (Y ^ m) ^ ((2 : ℕ) : ℝ) := Real.rpow_mul hY.le m _
      _ = (Y ^ m) ^ 2 := Real.rpow_natCast (Y ^ m) 2
  have hprod_le : (C1 * X ^ (1 - δ) * Y) * (C2 * X * Y ^ (2 * m - 1) * (Real.log X) ^ e) ≤
      (Real.sqrt (C1 * C2 * Clog) * X * Y ^ m) ^ 2 := by
    calc (C1 * X ^ (1 - δ) * Y) * (C2 * X * Y ^ (2 * m - 1) * (Real.log X) ^ e)
        = C1 * C2 * (X ^ (1 - δ) * X) * (Y * Y ^ (2 * m - 1)) * (Real.log X) ^ e := by ring
      _ = C1 * C2 * (X ^ 2 * X ^ (-δ)) * (Y ^ m) ^ 2 * (Real.log X) ^ e := by rw [hXcomb, hYcomb]
      _ = C1 * C2 * X ^ 2 * (Y ^ m) ^ 2 * ((Real.log X) ^ e * X ^ (-δ)) := by ring
      _ ≤ C1 * C2 * X ^ 2 * (Y ^ m) ^ 2 * Clog :=
          mul_le_mul_of_nonneg_left (hlog_bound X hX) (by positivity)
      _ = (Real.sqrt (C1 * C2 * Clog)) ^ 2 * X ^ 2 * (Y ^ m) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; ring
      _ = (Real.sqrt (C1 * C2 * Clog) * X * Y ^ m) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans (hprod_sum.trans hprod_le))

/-- Version `E = W - S` (copie de `edge_moment_of_diff`, renommee) : combine
    `edge_square` (`∑ ‖E‖²`), le moment `(4m-2)` derive du Perron pointwise
    (`perron_unsmoothed_moment`, borne `∑ ‖W‖^(4m-2)`) et le moment
    `4m - 2` de la partie lissée (`∑ ‖S‖^(4m-2)`). L'hypothèse `0 ≤ e2` du source
    est supprimée (inutilisée : seul `e1` sert, via `le_max_left`), ce qui permet
    d'absorber un exposant lisse `e2` de signe quelconque. -/
theorem edge_moment_of_diff_skeleton {m δ e1 e2 C1 C2 C3 : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (he1 : 0 ≤ e1)
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3) :
    ∃ C > 0, ∀ {ι : Type u} (X Y : ℝ) (D : Finset ι) (E W S : ι → ℂ),
      3 ≤ X → 0 < Y →
      (∀ d ∈ D, E d = W d - S d) →
      (∑ d ∈ D, ‖E d‖ ^ 2) ≤ C1 * X ^ (1 - δ) * Y →
      (∑ d ∈ D, ‖W d‖ ^ (4 * m - 2)) ≤ C2 * X * Y ^ (2 * m - 1) * (Real.log X) ^ e1 →
      (∑ d ∈ D, ‖S d‖ ^ (4 * m - 2)) ≤ C3 * X * Y ^ (2 * m - 1) * (Real.log X) ^ e2 →
      (∑ d ∈ D, ‖E d‖ ^ (2 * m)) ≤ C * X * Y ^ m := by
  have hemax : 0 ≤ max e1 e2 := le_trans he1 (le_max_left e1 e2)
  have hC23 : 0 < 2 ^ (4 * m - 2) * (C2 + C3) := by positivity
  obtain ⟨C, hC, hcore⟩ := edge_moment_of_sq_and_higher_skeleton hm hδ hemax hC1 hC23
  refine ⟨C, hC, fun X Y D E W S hX hY hdiff hsq hW hS => ?_⟩
  have hlog1 : 1 ≤ Real.log X := by
    have : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_three hX
    linarith [Real.log_lt_log (Real.exp_pos 1) this, Real.log_exp 1]
  have hp_nn : 0 ≤ 4 * m - 2 := by linarith
  have hEhigh : (∑ d ∈ D, ‖E d‖ ^ (4 * m - 2)) ≤
      (2 ^ (4 * m - 2) * (C2 + C3)) * X * Y ^ (2 * m - 1) * (Real.log X) ^ (max e1 e2) := by
    have hpt : ∀ d ∈ D, ‖E d‖ ^ (4 * m - 2) ≤
        2 ^ (4 * m - 2) * (‖W d‖ ^ (4 * m - 2) + ‖S d‖ ^ (4 * m - 2)) := by
      intro d hd
      have htri : ‖E d‖ ≤ ‖W d‖ + ‖S d‖ := by rw [hdiff d hd]; exact norm_sub_le _ _
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp_nn).trans
        (add_rpow_le_two_rpow_mul_skeleton (norm_nonneg _) (norm_nonneg _) hp_nn)
    have hsum1 : (∑ d ∈ D, ‖E d‖ ^ (4 * m - 2)) ≤
        2 ^ (4 * m - 2) * ((∑ d ∈ D, ‖W d‖ ^ (4 * m - 2)) + ∑ d ∈ D, ‖S d‖ ^ (4 * m - 2)) := by
      calc (∑ d ∈ D, ‖E d‖ ^ (4 * m - 2))
          ≤ ∑ d ∈ D, 2 ^ (4 * m - 2) * (‖W d‖ ^ (4 * m - 2) + ‖S d‖ ^ (4 * m - 2)) :=
            Finset.sum_le_sum hpt
        _ = 2 ^ (4 * m - 2) * ∑ d ∈ D, (‖W d‖ ^ (4 * m - 2) + ‖S d‖ ^ (4 * m - 2)) :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 ^ (4 * m - 2) * ((∑ d ∈ D, ‖W d‖ ^ (4 * m - 2)) + ∑ d ∈ D, ‖S d‖ ^ (4 * m - 2)) := by
            rw [Finset.sum_add_distrib]
    have hlog_le1 : (Real.log X) ^ e1 ≤ (Real.log X) ^ (max e1 e2) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left e1 e2)
    have hlog_le2 : (Real.log X) ^ e2 ≤ (Real.log X) ^ (max e1 e2) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right e1 e2)
    have hW' : (∑ d ∈ D, ‖W d‖ ^ (4 * m - 2)) ≤
        C2 * X * Y ^ (2 * m - 1) * (Real.log X) ^ (max e1 e2) :=
      hW.trans (mul_le_mul_of_nonneg_left hlog_le1 (by positivity))
    have hS' : (∑ d ∈ D, ‖S d‖ ^ (4 * m - 2)) ≤
        C3 * X * Y ^ (2 * m - 1) * (Real.log X) ^ (max e1 e2) :=
      hS.trans (mul_le_mul_of_nonneg_left hlog_le2 (by positivity))
    calc (∑ d ∈ D, ‖E d‖ ^ (4 * m - 2))
        ≤ 2 ^ (4 * m - 2) * ((∑ d ∈ D, ‖W d‖ ^ (4 * m - 2)) + ∑ d ∈ D, ‖S d‖ ^ (4 * m - 2)) := hsum1
      _ ≤ 2 ^ (4 * m - 2) * (C2 * X * Y ^ (2 * m - 1) * (Real.log X) ^ (max e1 e2) +
            C3 * X * Y ^ (2 * m - 1) * (Real.log X) ^ (max e1 e2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hW' hS') (by positivity)
      _ = (2 ^ (4 * m - 2) * (C2 + C3)) * X * Y ^ (2 * m - 1) * (Real.log X) ^ (max e1 e2) := by
          ring
  exact hcore X Y D E (by linarith) hY hsq hEhigh

/-- `m > φ ⇒ 2m - 1 > φ` (copie de `two_mul_sub_one_gt_phi`, renommee). -/
lemma two_mul_sub_one_gt_phi_skeleton {m : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m) :
    (1 + Real.sqrt 5) / 2 < 2 * m - 1 := by
  have h5 : (1:ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

/-- Bras lissé au moment `4m - 2` depuis un `smoothed_moment` universel en `m' > φ`
    (copie de `smoothed_arm_high_moment`, renommee, `ι` générique) :
    instanciation à `m' = 2m - 1` (`2m' = 4m - 2`, `Y^{m'} = Y^{2m-1}`). -/
theorem smoothed_arm_high_moment_skeleton {ι : Type u}
    (hsm : ∀ m' : ℝ, (1 + Real.sqrt 5) / 2 < m' →
      ∃ C' : ℝ, 0 < C' ∧ ∃ e' : ℝ, ∀ (X Y : ℝ) (D : Finset ι) (S : ι → ℂ),
        3 ≤ X → 10 ≤ Y → Y ≤ X →
          (∑ d ∈ D, ‖S d‖ ^ (2 * m')) ≤ C' * X * Y ^ m' * (Real.log X) ^ e')
    {m : ℝ} (hm : (1 + Real.sqrt 5) / 2 < m) :
    ∃ C3 : ℝ, 0 < C3 ∧ ∃ e2 : ℝ, ∀ (X Y : ℝ) (D : Finset ι) (S : ι → ℂ),
      3 ≤ X → 10 ≤ Y → Y ≤ X →
        (∑ d ∈ D, ‖S d‖ ^ (4 * m - 2)) ≤ C3 * X * Y ^ (2 * m - 1) * (Real.log X) ^ e2 := by
  obtain ⟨C', hC', e', hC'bound⟩ := hsm (2 * m - 1) (two_mul_sub_one_gt_phi_skeleton hm)
  refine ⟨C', hC', e', fun X Y D S hX hY hYX => ?_⟩
  rw [show (4 * m - 2 : ℝ) = 2 * (2 * m - 1) by ring]
  exact hC'bound X Y D S hX hY hYX

/-- **Assemblage abstrait du champ `edge_moment` de `GZMidRangeInputs`** (forme
    `∃ C uniforme`) : combine, pour `m > φ`,
    - `edge_square` (`∑ ‖E‖² ≤ C1e * X^{49/50} * Y`, exigée en grande plage
      `X^{1/25} ≤ Y` seulement),
    - `perron` (`∑ ‖W‖^{4m-2} ≤ C2w * X * Y^{2m-1} * (log X)^{e1w}`),
    - `smoothed_moment` universelle en `m' > φ` (`hsm`, niveau théorème : les
      `C'`, `e'` produits doivent être uniformes en `X, Y, D, S` pour que `C`
      le soit ; instanciée à `m' = 2m - 1`),
    - en petite plage `Y < X^{1/25}` : borne pointwise `‖E d‖ ≤ Ke` et
      cardinal `(D.card : ℝ) ≤ Cd * X` (abstrait : pas de borne de terme
      individuel disponible sans ces hypotheses).
    `C := Clg + Cd * Ke^{2m}` où `Clg` sort du Cauchy-Schwarz à `δ = 1/50`. -/
theorem edge_moment_of_inputs {ι : Type u} {m : ℝ} (hm : (1 + Real.sqrt 5) / 2 < m)
    {C1e C2w e1w Cd Ke : ℝ}
    (hC1e : 0 < C1e) (hC2w : 0 < C2w) (he1w : 0 ≤ e1w) (hCd : 0 ≤ Cd) (hKe : 0 ≤ Ke)
    (hsm : ∀ m' : ℝ, (1 + Real.sqrt 5) / 2 < m' →
      ∃ C' : ℝ, 0 < C' ∧ ∃ e' : ℝ, ∀ (X Y : ℝ) (D : Finset ι) (S : ι → ℂ),
        3 ≤ X → 10 ≤ Y → Y ≤ X →
          (∑ d ∈ D, ‖S d‖ ^ (2 * m')) ≤ C' * X * Y ^ m' * (Real.log X) ^ e') :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ) (D : Finset ι) (E W S : ι → ℂ),
      3 ≤ X → 10 ≤ Y → Y ≤ X →
      (∀ d ∈ D, E d = W d - S d) →
      (X ^ (1 / 25 : ℝ) ≤ Y → (∑ d ∈ D, ‖E d‖ ^ 2) ≤ C1e * X ^ (49 / 50 : ℝ) * Y) →
      ((∑ d ∈ D, ‖W d‖ ^ (4 * m - 2)) ≤
        C2w * X * Y ^ (2 * m - 1) * (Real.log X) ^ e1w) →
      (Y < X ^ (1 / 25 : ℝ) → ∀ d ∈ D, ‖E d‖ ≤ Ke) →
      ((D.card : ℝ) ≤ Cd * X) →
      (∑ d ∈ D, ‖E d‖ ^ (2 * m)) ≤ C * X * Y ^ m := by
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  obtain ⟨C3, hC3, e2, hS3⟩ := smoothed_arm_high_moment_skeleton hsm hm
  have hδ150 : (0 : ℝ) < 1 / 50 := by norm_num
  obtain ⟨Clg, hClg, hdiff⟩ := edge_moment_of_diff_skeleton
    (m := m) (δ := 1 / 50) (e1 := e1w) (e2 := e2) (C1 := C1e) (C2 := C2w) (C3 := C3)
    hm1 hδ150 he1w hC1e hC2w hC3
  have hKe2m : (0 : ℝ) ≤ Ke ^ (2 * m) := Real.rpow_nonneg hKe _
  have hCdKe : (0 : ℝ) ≤ Cd * Ke ^ (2 * m) := mul_nonneg hCd hKe2m
  refine ⟨Clg + Cd * Ke ^ (2 * m), ?_, ?_⟩
  · linarith
  refine fun X Y D E W S hX hY hYX hpts hedge_sq hW hEpt hcard => ?_
  have hYpos : (0 : ℝ) < Y := by linarith
  by_cases hYU : X ^ (1 / 25 : ℝ) ≤ Y
  · -- grande plage : Cauchy-Schwarz via edge_moment_of_diff_skeleton
    have hsq : (∑ d ∈ D, ‖E d‖ ^ 2) ≤ C1e * X ^ (1 - (1 : ℝ) / 50) * Y := by
      have h := hedge_sq hYU
      rw [show (49 / 50 : ℝ) = 1 - 1 / 50 by norm_num] at h
      exact h
    have hSbound := hS3 X Y D S hX hY hYX
    have hle := hdiff X Y D E W S hX hYpos hpts hsq hW hSbound
    calc (∑ d ∈ D, ‖E d‖ ^ (2 * m))
        ≤ Clg * X * Y ^ m := hle
      _ ≤ (Clg + Cd * Ke ^ (2 * m)) * X * Y ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCdKe) (by linarith))
            (Real.rpow_nonneg (by linarith) _)
  · -- petite plage : borne pointwise `‖E d‖ ≤ Ke` + cardinal `|D| ≤ Cd * X`
    have hYU' : Y < X ^ (1 / 25 : ℝ) := lt_of_not_ge hYU
    have hpt := hEpt hYU'
    have hY1 : (1 : ℝ) ≤ Y ^ m := by
      have h := Real.rpow_le_rpow (show (0:ℝ) ≤ (1:ℝ) by norm_num)
        (show (1:ℝ) ≤ Y by linarith) (le_of_lt hm_pos)
      rwa [Real.one_rpow] at h
    have hCX : (0 : ℝ) ≤ Cd * Ke ^ (2 * m) * X := mul_nonneg hCdKe (by linarith)
    calc (∑ d ∈ D, ‖E d‖ ^ (2 * m))
        ≤ ∑ _d ∈ D, Ke ^ (2 * m) :=
          Finset.sum_le_sum fun d hd =>
            Real.rpow_le_rpow (norm_nonneg _) (hpt d hd) (by linarith)
      _ = (D.card : ℝ) * Ke ^ (2 * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cd * X * Ke ^ (2 * m) := mul_le_mul_of_nonneg_right hcard hKe2m
      _ = Cd * Ke ^ (2 * m) * X := by ring
      _ ≤ Cd * Ke ^ (2 * m) * X * Y ^ m := by
          conv_lhs => rw [← mul_one (Cd * Ke ^ (2 * m) * X)]
          exact mul_le_mul_of_nonneg_left hY1 hCX
      _ ≤ (Clg + Cd * Ke ^ (2 * m)) * X * Y ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left (le_of_lt hClg)) (by linarith))
            (Real.rpow_nonneg (by linarith) _)

#print axioms edge_moment_of_inputs

/-! ## SECTION B : rampe de lissage `gzPhiU` (GzPhiU.lean)

Rampe continue affine par morceaux : `1` sous le seuil `1 - 1/U`,
decroissance lineaire `U * (1 - t)` jusqu'a `0` en `t = 1`, `0` au-dela.
Fournit `ΦU`, `hΦ_one`, `hΦ_bdd` de `GZMidRangeInputs`. -/

/-- Rampe de lissage a l'echelle `U` : `1` si `t ≤ 1 - 1/U`,
    sinon `max 0 (U * (1 - t))`. -/
noncomputable def gzPhiU (U t : ℝ) : ℝ :=
  if t ≤ 1 - 1 / U then 1 else max 0 (U * (1 - t))

/-- `gzPhiU U t = 1` sous le seuil `t ≤ 1 - 1/U` (champ `hΦ_one`). -/
theorem gzPhiU_one (U : ℝ) (_hU : 2 ≤ U) (t : ℝ) (ht : t ≤ 1 - 1 / U) :
    gzPhiU U t = 1 :=
  ite_eq_left ht

/-- `|gzPhiU U t| ≤ 1` pour `U ≥ 2` (champ `hΦ_bdd`). -/
theorem gzPhiU_bdd (U : ℝ) (hU : 2 ≤ U) (t : ℝ) : |gzPhiU U t| ≤ 1 := by
  have hUpos : (0:ℝ) < U := by linarith
  unfold gzPhiU
  by_cases ht : t ≤ 1 - 1 / U
  · rw [ite_eq_left ht]
    norm_num
  · rw [ite_eq_right ht]
    push Not at ht
    have h1t : (1:ℝ) - t < 1 / U := by linarith
    have hlt : U * (1 - t) < U * (1 / U) := mul_lt_mul_of_pos_left h1t hUpos
    rw [mul_one_div, div_self (ne_of_gt hUpos)] at hlt
    have hUt : U * (1 - t) ≤ 1 := hlt.le
    rw [abs_of_nonneg (le_max_left (0:ℝ) (U * (1 - t)))]
    exact max_le (by norm_num) hUt

/-! ## SECTION C : codage uniforme `classCharVal` / `classWTermOf` / `classLHalfOf`

Codage par classe `j : Fin 6` des objets `ℕ → ℂ`, pour instance uniforme
des atomes et des moteurs (`classSupport : ℝ → Finset ℕ`,
`L8 : ℕ → ℝ → ℂ`, `classWTerm : (j) (d0) (w) (Y)`). `d₀ = 0` renvoie `0`
par convention (jamais atteint sur `classSupport j X`). -/

/-- `n ↦ χ_{j,d₀}(n)` pour `j ∈ {0,1}` (Jacobi `J(·|d₀)`); `0` si `d₀ = 0`. -/
noncomputable def classCharValF12 (d₀ n : ℕ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    jacobiDirichletChar d₀ (n : ZMod d₀)

/-- `n ↦ χ_{j,d₀}(n)` pour `j ∈ {2,3}` (`χ_{-4}·J`, niveau `4·d₀`). -/
noncomputable def classCharValF34 (d₀ n : ℕ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    classCharF34 false d₀ (n : ZMod (4 * d₀))

/-- `n ↦ χ_{j,d₀}(n)` pour `j = 4` (`χ_8·J`, niveau `8·d₀`). -/
noncomputable def classCharValF5 (d₀ n : ℕ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    classCharF5 d₀ (n : ZMod (8 * d₀))

/-- `n ↦ χ_{j,d₀}(n)` pour `j = 5` (`χ_{-8}·J`, niveau `8·d₀`). -/
noncomputable def classCharValF6 (d₀ n : ℕ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    classCharF6 d₀ (n : ZMod (8 * d₀))

/-- `n ↦ χ_{j,d₀}(n)` uniforme sur les 6 classes. -/
noncomputable def classCharVal (j : Fin 6) (d₀ n : ℕ) : ℂ :=
  match j.val with
  | 0 => classCharValF12 d₀ n
  | 1 => classCharValF12 d₀ n
  | 2 => classCharValF34 d₀ n
  | 3 => classCharValF34 d₀ n
  | 4 => classCharValF5 d₀ n
  | _ => classCharValF6 d₀ n

/-- Somme ponderee `∑_{1 ≤ n ≤ ⌊Y⌋} χ_{j,d₀}(n)·w n` (instanciation du
    parametre `classWTerm` de `GZLiteratureResidual`). -/
noncomputable def classWTermOf (j : Fin 6) (d₀ : ℕ) (w : ℕ → ℂ) (Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharVal j d₀ n * w n

/-- Somme de caracteres a coupure seche (`w ≡ 1`). -/
noncomputable def classWVal (j : Fin 6) (d₀ : ℕ) (Y : ℝ) : ℂ :=
  classWTermOf j d₀ (fun _ => (1 : ℂ)) Y

/-- Somme lissee `∑ χ_{j,d₀}(n)·Φ(n/Y)`. -/
noncomputable def classSVal (j : Fin 6) (d₀ : ℕ) (Φ : ℝ → ℝ) (Y : ℝ) : ℂ :=
  classWTermOf j d₀ (fun n => (Φ (n / Y) : ℂ)) Y

/-- Somme de bord `∑ χ_{j,d₀}(n)·(1 - Φ(n/Y))`. -/
noncomputable def classEVal (j : Fin 6) (d₀ : ℕ) (Φ : ℝ → ℝ) (Y : ℝ) : ℂ :=
  classWTermOf j d₀ (fun n => (1 - Φ (n / Y) : ℂ)) Y

lemma classCharValF12_apply {d₀ n : ℕ} [NeZero d₀] :
    classCharValF12 d₀ n = jacobiDirichletChar d₀ (n : ZMod d₀) := by
  unfold classCharValF12
  rw [dite_eq_right (NeZero.ne d₀)]

lemma classCharValF34_apply {d₀ n : ℕ} [NeZero d₀] :
    classCharValF34 d₀ n = classCharF34 false d₀ (n : ZMod (4 * d₀)) := by
  haveI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  unfold classCharValF34
  rw [dite_eq_right (NeZero.ne d₀)]

lemma classCharValF5_apply {d₀ n : ℕ} [NeZero d₀] :
    classCharValF5 d₀ n = classCharF5 d₀ (n : ZMod (8 * d₀)) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  unfold classCharValF5
  rw [dite_eq_right (NeZero.ne d₀)]

lemma classCharValF6_apply {d₀ n : ℕ} [NeZero d₀] :
    classCharValF6 d₀ n = classCharF6 d₀ (n : ZMod (8 * d₀)) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  unfold classCharValF6
  rw [dite_eq_right (NeZero.ne d₀)]

/-- Tout `d₀` du support de la classe `j` est `≠ 0` (les `Icc` partent de
    `1` ou `2`). -/
lemma classSupport_ne_zero {j : Fin 6} {X : ℝ} {d₀ : ℕ}
    (hd : d₀ ∈ classSupport j X) : d₀ ≠ 0 := by
  fin_cases j <;> unfold classSupport at hd <;>
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd <;> omega

/-- `classEVal = classWVal - classSVal` (scission ponctuelle `χ·(1-Φ)`). -/
lemma classEVal_eq_sub (j : Fin 6) (d₀ : ℕ) (Φ : ℝ → ℝ) (Y : ℝ) :
    classEVal j d₀ Φ Y = classWVal j d₀ Y - classSVal j d₀ Φ Y := by
  unfold classEVal classWVal classSVal classWTermOf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Forme `smoothedCharSum` de `smoothedTermClass0` (`d₀ ≠ 0`). -/
lemma smoothedTermClass0_eq_SVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    smoothedTermClass0 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF12 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m) := by
  have hsum : smoothedCharSum (jacobiDirichletChar d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF12 d₀ n * (Φ (n / Y) : ℂ) := by
    unfold smoothedCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF12_apply]
  unfold smoothedTermClass0
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖smoothedCharSum (jacobiDirichletChar d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- Forme `smoothedCharSum` de `smoothedTermClass23` (`d₀ ≠ 0`). -/
lemma smoothedTermClass23_eq_SVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    smoothedTermClass23 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF34 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m) := by
  haveI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  have hsum : smoothedCharSum (classCharF34 false d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF34 d₀ n * (Φ (n / Y) : ℂ) := by
    unfold smoothedCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF34_apply]
  unfold smoothedTermClass23
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖smoothedCharSum (classCharF34 false d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- Forme `smoothedCharSum` de `smoothedTermClass4` (`d₀ ≠ 0`). -/
lemma smoothedTermClass4_eq_SVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    smoothedTermClass4 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF5 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  have hsum : smoothedCharSum (classCharF5 d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF5 d₀ n * (Φ (n / Y) : ℂ) := by
    unfold smoothedCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF5_apply]
  unfold smoothedTermClass4
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖smoothedCharSum (classCharF5 d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- Forme `smoothedCharSum` de `smoothedTermClass5` (`d₀ ≠ 0`). -/
lemma smoothedTermClass5_eq_SVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    smoothedTermClass5 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF6 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  have hsum : smoothedCharSum (classCharF6 d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF6 d₀ n * (Φ (n / Y) : ℂ) := by
    unfold smoothedCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF6_apply]
  unfold smoothedTermClass5
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖smoothedCharSum (classCharF6 d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- `smoothedClassTerm j d₀ = ‖classSVal j d₀‖^{2m}` pour `d₀ ≠ 0`. -/
lemma smoothedClassTerm_eq_classSVal {j : Fin 6} {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    smoothedClassTerm j d₀ Φ Y m = ‖classSVal j d₀ Φ Y‖ ^ (2 * m) := by
  fin_cases j
  · show smoothedTermClass0 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF12 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m)
    exact smoothedTermClass0_eq_SVal Φ Y m
  · show smoothedTermClass0 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF12 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m)
    exact smoothedTermClass0_eq_SVal Φ Y m
  · show smoothedTermClass23 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF34 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m)
    exact smoothedTermClass23_eq_SVal Φ Y m
  · show smoothedTermClass23 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF34 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m)
    exact smoothedTermClass23_eq_SVal Φ Y m
  · show smoothedTermClass4 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF5 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m)
    exact smoothedTermClass4_eq_SVal Φ Y m
  · show smoothedTermClass5 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, classCharValF6 d₀ n * (Φ (n / Y) : ℂ)‖ ^ (2 * m)
    exact smoothedTermClass5_eq_SVal Φ Y m

/-- Forme `edgeCharSum` de `edgeTermClass0` (`d₀ ≠ 0`). -/
lemma edgeTermClass0_eq_EVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    edgeTermClass0 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF12 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m) := by
  have hsum : edgeCharSum (jacobiDirichletChar d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF12 d₀ n * (1 - (Φ (n / Y) : ℂ)) := by
    unfold edgeCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF12_apply]
  unfold edgeTermClass0
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖edgeCharSum (jacobiDirichletChar d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- Forme `edgeCharSum` de `edgeTermClass23` (`d₀ ≠ 0`). -/
lemma edgeTermClass23_eq_EVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    edgeTermClass23 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF34 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m) := by
  haveI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  have hsum : edgeCharSum (classCharF34 false d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF34 d₀ n * (1 - (Φ (n / Y) : ℂ)) := by
    unfold edgeCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF34_apply]
  unfold edgeTermClass23
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖edgeCharSum (classCharF34 false d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- Forme `edgeCharSum` de `edgeTermClass4` (`d₀ ≠ 0`). -/
lemma edgeTermClass4_eq_EVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    edgeTermClass4 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF5 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  have hsum : edgeCharSum (classCharF5 d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF5 d₀ n * (1 - (Φ (n / Y) : ℂ)) := by
    unfold edgeCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF5_apply]
  unfold edgeTermClass4
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖edgeCharSum (classCharF5 d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- Forme `edgeCharSum` de `edgeTermClass5` (`d₀ ≠ 0`). -/
lemma edgeTermClass5_eq_EVal {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    edgeTermClass5 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF6 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  have hsum : edgeCharSum (classCharF6 d₀) Φ Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF6 d₀ n * (1 - (Φ (n / Y) : ℂ)) := by
    unfold edgeCharSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCharValF6_apply]
  unfold edgeTermClass5
  rw [dite_eq_right (NeZero.ne d₀)]
  show ‖edgeCharSum (classCharF6 d₀) Φ Y‖ ^ (2 * m) = _
  rw [hsum]

/-- `edgeClassTerm j d₀ = ‖classEVal j d₀‖^{2m}` pour `d₀ ≠ 0`. -/
lemma edgeClassTerm_eq_classEVal {j : Fin 6} {d₀ : ℕ} [NeZero d₀]
    (Φ : ℝ → ℝ) (Y m : ℝ) :
    edgeClassTerm j d₀ Φ Y m = ‖classEVal j d₀ Φ Y‖ ^ (2 * m) := by
  fin_cases j
  · show edgeTermClass0 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF12 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m)
    exact edgeTermClass0_eq_EVal Φ Y m
  · show edgeTermClass0 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF12 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m)
    exact edgeTermClass0_eq_EVal Φ Y m
  · show edgeTermClass23 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF34 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m)
    exact edgeTermClass23_eq_EVal Φ Y m
  · show edgeTermClass23 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF34 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m)
    exact edgeTermClass23_eq_EVal Φ Y m
  · show edgeTermClass4 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF5 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m)
    exact edgeTermClass4_eq_EVal Φ Y m
  · show edgeTermClass5 d₀ Φ Y m =
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        classCharValF6 d₀ n * (1 - (Φ (n / Y) : ℂ))‖ ^ (2 * m)
    exact edgeTermClass5_eq_EVal Φ Y m

/-- `smoothedClassMoment = ∑ ‖classSVal‖^{2m}` (forme jointure). -/
lemma smoothedClassMoment_eq (j : Fin 6) (Φ : ℝ → ℝ) (X Y m : ℝ) :
    smoothedClassMoment j Φ X Y m =
      ∑ d₀ ∈ classSupport j X, ‖classSVal j d₀ Φ Y‖ ^ (2 * m) := by
  unfold smoothedClassMoment
  refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
  haveI : NeZero d₀ := ⟨classSupport_ne_zero hd₀⟩
  exact smoothedClassTerm_eq_classSVal Φ Y m

/-- `edgeClassMoment = ∑ ‖classEVal‖^{2m}` (forme jointure). -/
lemma edgeClassMoment_eq (j : Fin 6) (Φ : ℝ → ℝ) (X Y m : ℝ) :
    edgeClassMoment j Φ X Y m =
      ∑ d₀ ∈ classSupport j X, ‖classEVal j d₀ Φ Y‖ ^ (2 * m) := by
  unfold edgeClassMoment
  refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
  haveI : NeZero d₀ := ⟨classSupport_ne_zero hd₀⟩
  exact edgeClassTerm_eq_classEVal Φ Y m

/-- `t ↦ L(1/2 + it, J(·|d₀))`, classes `ℱ₁,ℱ₂` (`0` si `d₀ = 0`). -/
noncomputable def classLHalfF12 (d₀ : ℕ) (t : ℝ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    DirichletCharacter.LFunction (jacobiDirichletChar d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

/-- `t ↦ L(1/2 + it, χ_{-4}·J)`, classes `ℱ₃,ℱ₄` (`0` si `d₀ = 0`). -/
noncomputable def classLHalfF34 (d₀ : ℕ) (t : ℝ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    DirichletCharacter.LFunction (classCharF34 false d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

/-- `t ↦ L(1/2 + it, χ_8·J)`, classe `ℱ₅` (`0` si `d₀ = 0`). -/
noncomputable def classLHalfF5 (d₀ : ℕ) (t : ℝ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    DirichletCharacter.LFunction (classCharF5 d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

/-- `t ↦ L(1/2 + it, χ_{-8}·J)`, classe `ℱ₆` (`0` si `d₀ = 0`). -/
noncomputable def classLHalfF6 (d₀ : ℕ) (t : ℝ) : ℂ :=
  if hd0 : d₀ = 0 then 0 else
    letI : NeZero d₀ := ⟨hd0⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
    DirichletCharacter.LFunction (classCharF6 d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)

/-- `classLHalf : ℕ → ℝ → ℂ` uniforme (`L` au niveau naturel de la classe,
    `σ = 1/2`). Sert pour `classLHalf` ET `L8` dans les moteurs
    (`hlift` devient `x ≤ 4x`, trivial). -/
noncomputable def classLHalfOf (j : Fin 6) (d₀ : ℕ) (t : ℝ) : ℂ :=
  match j.val with
  | 0 => classLHalfF12 d₀ t
  | 1 => classLHalfF12 d₀ t
  | 2 => classLHalfF34 d₀ t
  | 3 => classLHalfF34 d₀ t
  | 4 => classLHalfF5 d₀ t
  | _ => classLHalfF6 d₀ t

lemma classLHalfF12_eval {d₀ : ℕ} [NeZero d₀] (t : ℝ) :
    classLHalfF12 d₀ t = DirichletCharacter.LFunction (jacobiDirichletChar d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  unfold classLHalfF12
  rw [dite_eq_right (NeZero.ne d₀)]

lemma classLHalfF34_eval {d₀ : ℕ} [NeZero d₀] (t : ℝ) :
    classLHalfF34 d₀ t = DirichletCharacter.LFunction (classCharF34 false d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  haveI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  unfold classLHalfF34
  rw [dite_eq_right (NeZero.ne d₀)]

lemma classLHalfF5_eval {d₀ : ℕ} [NeZero d₀] (t : ℝ) :
    classLHalfF5 d₀ t = DirichletCharacter.LFunction (classCharF5 d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  unfold classLHalfF5
  rw [dite_eq_right (NeZero.ne d₀)]

lemma classLHalfF6_eval {d₀ : ℕ} [NeZero d₀] (t : ℝ) :
    classLHalfF6 d₀ t = DirichletCharacter.LFunction (classCharF6 d₀)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  unfold classLHalfF6
  rw [dite_eq_right (NeZero.ne d₀)]

/-- Continuite de `t ↦ ‖L(1/2 + it, χ)‖` (`LFunction` differentiable en
    `1/2 + it`, car `(1/2 + it).re = 1/2 ≠ 1`). -/
lemma continuous_norm_LFunction_half {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ‖DirichletCharacter.LFunction χ
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) := by
  have hL : ∀ t : ℝ, DifferentiableAt ℂ (DirichletCharacter.LFunction χ)
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := fun t => by
    apply DirichletCharacter.differentiableAt_LFunction
    left
    intro h1
    have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = (1 : ℂ).re := by
      rw [h1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re] at hre
    norm_num at hre
  have hmap : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply Continuous.norm
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (hL t).continuousAt.comp
    (f := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) hmap.continuousAt

lemma continuous_norm_classLHalfF12 {d₀ : ℕ} [NeZero d₀] :
    Continuous (fun t : ℝ => ‖classLHalfF12 d₀ t‖) := by
  simp only [classLHalfF12_eval]
  exact continuous_norm_LFunction_half _

lemma continuous_norm_classLHalfF34 {d₀ : ℕ} [NeZero d₀] :
    Continuous (fun t : ℝ => ‖classLHalfF34 d₀ t‖) := by
  haveI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  simp only [classLHalfF34_eval]
  exact continuous_norm_LFunction_half _

lemma continuous_norm_classLHalfF5 {d₀ : ℕ} [NeZero d₀] :
    Continuous (fun t : ℝ => ‖classLHalfF5 d₀ t‖) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  simp only [classLHalfF5_eval]
  exact continuous_norm_LFunction_half _

lemma continuous_norm_classLHalfF6 {d₀ : ℕ} [NeZero d₀] :
    Continuous (fun t : ℝ => ‖classLHalfF6 d₀ t‖) := by
  haveI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d₀)⟩
  simp only [classLHalfF6_eval]
  exact continuous_norm_LFunction_half _

/-- Continuite uniforme `hcont_cl`/`hcont_L8` (meme fonction). -/
lemma continuous_norm_classLHalfOf {j : Fin 6} {d₀ : ℕ} (hd0 : d₀ ≠ 0) :
    Continuous (fun t : ℝ => ‖classLHalfOf j d₀ t‖) := by
  haveI : NeZero d₀ := ⟨hd0⟩
  fin_cases j
  · show Continuous (fun t : ℝ => ‖classLHalfF12 d₀ t‖)
    exact continuous_norm_classLHalfF12
  · show Continuous (fun t : ℝ => ‖classLHalfF12 d₀ t‖)
    exact continuous_norm_classLHalfF12
  · show Continuous (fun t : ℝ => ‖classLHalfF34 d₀ t‖)
    exact continuous_norm_classLHalfF34
  · show Continuous (fun t : ℝ => ‖classLHalfF34 d₀ t‖)
    exact continuous_norm_classLHalfF34
  · show Continuous (fun t : ℝ => ‖classLHalfF5 d₀ t‖)
    exact continuous_norm_classLHalfF5
  · show Continuous (fun t : ℝ => ‖classLHalfF6 d₀ t‖)
    exact continuous_norm_classLHalfF6

/-- `hlift` trivial : `classLHalfOf` sert pour `classLHalf` ET `L8`
    (`x ≤ 4·x` pour `x ≥ 0`). -/
lemma classLHalf_le_four_self (j : Fin 6) (d₀ : ℕ) (t : ℝ) :
    ‖classLHalfOf j d₀ t‖ ≤ 4 * ‖classLHalfOf j d₀ t‖ := by
  have h := norm_nonneg (classLHalfOf j d₀ t)
  linarith

/-!
## Brique 1 (Mismatch #2) : Relèvement imprimitif `8 * d0` ↔ caractère primitif (`d0` / `4*d0` / `8*d0`)
-/

private lemma dirichletChar_norm_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ZMod q) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    have hu : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    have hpow : (χ u) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, hu, map_one]
    have hnorm : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    exact le_of_pow_le_pow_left₀ hpos.ne' zero_le_one (by rw [one_pow]; exact hnorm.le)
  · rw [MulChar.map_nonunit χ hx, norm_zero]; exact zero_le_one

private lemma two_rpow_neg_half_le_three_quarters : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -(1 : ℝ) by push_cast; ring, Real.rpow_neg_one]
    norm_num
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

/-- Factorisation exacte de `L(χ, s)` en niveau `8 * d0` vers `L(χ.primitiveCharacter, s)`
lorsque `d0 ∣ χ.conductor` : seul le facteur d'Euler en `p = 2` peut être non trivial. -/
theorem LFunction_eight_mul_eq_primitive_mul_two_factor
    {d0 : ℕ} [NeZero d0] [NeZero (8 * d0)]
    (χ : DirichletCharacter ℂ (8 * d0))
    (hd0_dvd : d0 ∣ χ.conductor)
    {s : ℂ} (h : χ ≠ 1 ∨ s ≠ 1) :
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ s =
      DirichletCharacter.LFunction χ.primitiveCharacter s *
        (1 - χ.primitiveCharacter (2 : ZMod χ.conductor) * (2 : ℂ) ^ (-s)) := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases h with hχ | hs
    · left
      intro h1
      apply hχ
      calc χ = DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
            (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
        _ = 1 := by rw [h1, map_one]
    · exact Or.inr hs
  have hfac :=
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hprim
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at hfac
  rw [hfac]
  congr 1
  have h2mem : 2 ∈ (8 * d0).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨4 * d0, by ring⟩, NeZero.ne (8 * d0)⟩
  refine Finset.prod_eq_single 2 (fun p hp hp2 => ?_) (fun hnot => absurd h2mem hnot)
  have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd_8d0 : p ∣ 8 * d0 := (Nat.mem_primeFactors.mp hp).2.1
  have hp_dvd_d0 : p ∣ d0 := by
    rcases hp_prime.dvd_mul.mp hp_dvd_8d0 with h8 | hd
    · exfalso
      have h2pow : p ∣ 2 ^ 3 := by simpa using h8
      have h2dvd : p ∣ 2 := hp_prime.dvd_of_dvd_pow h2pow
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2dvd)
    · exact hd
  have hp_dvd_cond : p ∣ χ.conductor := dvd_trans hp_dvd_d0 hd0_dvd
  have hnotunit : ¬ IsUnit (p : ZMod χ.conductor) := by
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    have : p ∣ Nat.gcd p χ.conductor := Nat.dvd_gcd dvd_rfl hp_dvd_cond
    rw [hcop.gcd_eq_one] at this
    exact hp_prime.not_dvd_one this
  rw [MulChar.map_nonunit χ.primitiveCharacter hnotunit, zero_mul, sub_zero]

/-- Contrôle uniforme sur `Re s ≥ 1/2` entre le caractère primitif (conducteur `d0`/`4d0`/`8d0`)
et son relèvement `χ : DirichletCharacter ℂ (8 * d0)` : `‖L(χ.prim, s)‖ ≤ 4 * ‖L(χ, s)‖`. -/
theorem norm_LFunction_primitive_le_four_mul_eight_mul
    {d0 : ℕ} [NeZero d0] [NeZero (8 * d0)]
    (χ : DirichletCharacter ℂ (8 * d0))
    (hd0_dvd : d0 ∣ χ.conductor)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ ≤
      4 * ‖DirichletCharacter.LFunction χ s‖ := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have heq := LFunction_eight_mul_eq_primitive_mul_two_factor χ hd0_dvd h
  have hnorm_two : ‖χ.primitiveCharacter (2 : ZMod χ.conductor) * (2 : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
    rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.neg_re]
    have h1 := dirichletChar_norm_le_one χ.primitiveCharacter (2 : ZMod χ.conductor)
    have h2 : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ‖χ.primitiveCharacter (2 : ZMod χ.conductor)‖ * (2 : ℝ) ^ (-s.re)
        ≤ 1 * (3 / 4) := mul_le_mul h1 (h2.trans two_rpow_neg_half_le_three_quarters)
          (Real.rpow_nonneg (by norm_num) _) zero_le_one
      _ = 3 / 4 := one_mul _
  have hfac_ge : (1 / 4 : ℝ) ≤
      ‖(1 : ℂ) - χ.primitiveCharacter (2 : ZMod χ.conductor) * (2 : ℂ) ^ (-s)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ)
      (χ.primitiveCharacter (2 : ZMod χ.conductor) * (2 : ℂ) ^ (-s))
    rw [norm_one] at hrev
    linarith
  have hmul : (1 / 4 : ℝ) * ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ ≤
      ‖DirichletCharacter.LFunction χ s‖ := by
    rw [heq, norm_mul, mul_comm ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖]
    exact mul_le_mul_of_nonneg_right hfac_ge
      (norm_nonneg (DirichletCharacter.LFunction χ.primitiveCharacter s))
  linarith

theorem norm_LFunction_eight_mul_le_two_mul_primitive
    {d0 : ℕ} [NeZero d0] [NeZero (8 * d0)]
    (χ : DirichletCharacter ℂ (8 * d0))
    (hd0_dvd : d0 ∣ χ.conductor)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖DirichletCharacter.LFunction χ s‖ ≤
      2 * ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have heq := LFunction_eight_mul_eq_primitive_mul_two_factor χ hd0_dvd h
  have hnorm_two : ‖χ.primitiveCharacter (2 : ZMod χ.conductor) * (2 : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
    rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), Complex.neg_re]
    have h1 := dirichletChar_norm_le_one χ.primitiveCharacter (2 : ZMod χ.conductor)
    have h2 : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ‖χ.primitiveCharacter (2 : ZMod χ.conductor)‖ * (2 : ℝ) ^ (-s.re)
        ≤ 1 * (3 / 4) := mul_le_mul h1 (h2.trans two_rpow_neg_half_le_three_quarters)
          (Real.rpow_nonneg (by norm_num) _) zero_le_one
      _ = 3 / 4 := one_mul _
  have hfac_le : ‖(1 : ℂ) - χ.primitiveCharacter (2 : ZMod χ.conductor) * (2 : ℂ) ^ (-s)‖ ≤ 2 := by
    have htri := norm_sub_le (1 : ℂ)
      (χ.primitiveCharacter (2 : ZMod χ.conductor) * (2 : ℂ) ^ (-s))
    rw [norm_one] at htri
    linarith
  rw [heq, norm_mul, mul_comm ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖]
  exact mul_le_mul_of_nonneg_right hfac_le
    (norm_nonneg (DirichletCharacter.LFunction χ.primitiveCharacter s))

/-!
## Brique 2 (Mismatch #3) : Hölder/Jensen `(∫ f w)^(2m)` → triple intégrale décalée `(2m - 2, 1, 1)` + échange `∑_{d0}`
-/

private lemma young_tangent_rpow {x c p : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hp : 1 ≤ p) :
    p * x * c ^ (p - 1) ≤ x ^ p + (p - 1) * c ^ p := by
  have hp_pos : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp
    linarith
  have hwsum : 1 / p + (1 - 1 / p) = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hx p) (Real.rpow_nonneg hc p) hwsum
  have h1 : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have h2 : (c ^ p) ^ (1 - 1 / p) = c ^ (p - 1) := by
    rw [← Real.rpow_mul hc]
    congr 1; field_simp [hp_pos.ne']
  rw [h1, h2] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp_pos.le
  have hrhs : p * (1 / p * x ^ p + (1 - 1 / p) * c ^ p) = x ^ p + (p - 1) * c ^ p := by
    field_simp [hp_pos.ne']
  linarith

/-- Inégalité de Jensen/Hölder pondérée sur un ensemble mesurable `s ⊆ ℝ`. -/
theorem rpow_integral_mul_le {s : Set ℝ} (hs : MeasurableSet s) {f w : ℝ → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hf_nn : ∀ t ∈ s, 0 ≤ f t) (hw_nn : ∀ t ∈ s, 0 ≤ w t)
    (hw_int : MeasureTheory.IntegrableOn w s)
    (hfw_int : MeasureTheory.IntegrableOn (fun t => f t * w t) s)
    (hfpw_int : MeasureTheory.IntegrableOn (fun t => f t ^ p * w t) s)
    (hW_pos : 0 < ∫ t in s, w t) :
    (∫ t in s, f t * w t) ^ p ≤
      (∫ t in s, w t) ^ (p - 1) * ∫ t in s, f t ^ p * w t := by
  set A : ℝ := ∫ t in s, f t * w t
  set W : ℝ := ∫ t in s, w t
  have hA_nn : 0 ≤ A := MeasureTheory.setIntegral_nonneg hs fun t ht =>
    mul_nonneg (hf_nn t ht) (hw_nn t ht)
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (by linarith)]
    exact mul_nonneg (Real.rpow_nonneg hW_pos.le _)
      (MeasureTheory.setIntegral_nonneg hs fun t ht =>
        mul_nonneg (Real.rpow_nonneg (hf_nn t ht) p) (hw_nn t ht))
  · set c : ℝ := A / W
    have hc_pos : 0 < c := div_pos hA_pos hW_pos
    have hpt : ∀ t ∈ s, p * c ^ (p - 1) * (f t * w t) ≤
        f t ^ p * w t + (p - 1) * c ^ p * w t := by
      intro t ht
      have hyt := young_tangent_rpow (hf_nn t ht) hc_pos.le hp
      have hmul := mul_le_mul_of_nonneg_right hyt (hw_nn t ht)
      linarith
    have hint_lhs : MeasureTheory.IntegrableOn (fun t => p * c ^ (p - 1) * (f t * w t)) s :=
      hfw_int.const_mul _
    have hint_rhs : MeasureTheory.IntegrableOn (fun t => f t ^ p * w t + (p - 1) * c ^ p * w t) s :=
      hfpw_int.add (hw_int.const_mul _)
    have hint_le := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs hs hpt
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hfpw_int (hw_int.const_mul _),
      MeasureTheory.integral_const_mul] at hint_le
    have hcp : c ^ p * W = A ^ p / W ^ (p - 1) := by
      have hW_eq : W ^ p = W ^ (p - 1) * W := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hW_pos, Real.rpow_one]
      have hWp1 : (0 : ℝ) < W ^ (p - 1) := Real.rpow_pos_of_pos hW_pos _
      dsimp only [c]
      rw [Real.div_rpow hA_pos.le hW_pos.le, hW_eq, div_mul_eq_mul_div₀,
        div_eq_div_iff (mul_ne_zero hWp1.ne' hW_pos.ne') hWp1.ne']
      ring
    have hcp1 : c ^ (p - 1) * A = A ^ p / W ^ (p - 1) := by
      have hA_eq : A ^ (p - 1) * A = A ^ p := by
        nth_rewrite 2 [← Real.rpow_one A]
        rw [← Real.rpow_add hA_pos, sub_add_cancel]
      dsimp only [c]
      rw [Real.div_rpow hA_pos.le hW_pos.le, div_mul_eq_mul_div₀, hA_eq]
    have hdiv_le : A ^ p / W ^ (p - 1) ≤ ∫ t in s, f t ^ p * w t := by
      have h1 : p * (c ^ (p - 1) * A) = p * (A ^ p / W ^ (p - 1)) := by rw [hcp1]
      have h2 : (p - 1) * (c ^ p * W) = (p - 1) * (A ^ p / W ^ (p - 1)) := by rw [hcp]
      linarith
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hW_pos (p - 1))).mp hdiv_le).trans_eq (mul_comm _ _)

/-- Réduction `∑_{d ∈ D} (∫_s f d * w)^(2m)` vers la triple intégrale de la somme décalée
`(2m - 2, 1, 1)` (cas `k = 2`, `m ≥ 3/2`, échange fini `∑` / `∭` sans Fubini infini). -/
theorem sum_rpow_integral_le_triple_shifted {ι : Type*} (D : Finset ι)
    {s : Set ℝ} (hs : MeasurableSet s) {f : ι → ℝ → ℝ} {w : ℝ → ℝ} {m : ℝ}
    (hm : (3 : ℝ) / 2 ≤ m)
    (hf_nn : ∀ d ∈ D, ∀ t ∈ s, 0 ≤ f d t) (hw_nn : ∀ t ∈ s, 0 ≤ w t)
    (hw_int : MeasureTheory.IntegrableOn w s)
    (hfw_int : ∀ d ∈ D, MeasureTheory.IntegrableOn (fun t => f d t * w t) s)
    (hfpw_int : ∀ d ∈ D, MeasureTheory.IntegrableOn (fun t => f d t ^ (2 * m - 2) * w t) s)
    (hW_pos : 0 < ∫ t in s, w t) :
    (∑ d ∈ D, (∫ t in s, f d t * w t) ^ (2 * m)) ≤
      (∫ t in s, w t) ^ (2 * m - 3) *
        ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
          (∑ d ∈ D, f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2 := by
  have hsingle : ∀ d ∈ D, (∫ t in s, f d t * w t) ^ (2 * m) ≤
      (∫ t in s, w t) ^ (2 * m - 3) *
        ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
          (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2 := by
    intro d hd
    set A : ℝ := ∫ t in s, f d t * w t
    have hA_nn : 0 ≤ A := MeasureTheory.setIntegral_nonneg hs fun t ht =>
      mul_nonneg (hf_nn d hd t ht) (hw_nn t ht)
    have hA_split : A ^ (2 * m) = A ^ (2 * m - 2) * A * A := by
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · rw [← hA0, Real.zero_rpow (show (2 : ℝ) * m ≠ 0 by linarith),
          Real.zero_rpow (show (2 : ℝ) * m - 2 ≠ 0 by linarith)]; ring
      · conv_lhs => rw [show 2 * m = (2 * m - 2) + 1 + 1 by ring]
        rw [Real.rpow_add hA_pos, Real.rpow_add hA_pos, Real.rpow_one]
    have hjen := rpow_integral_mul_le hs (by linarith : 1 ≤ 2 * m - 2)
      (hf_nn d hd) hw_nn hw_int (hfw_int d hd) (hfpw_int d hd) hW_pos
    rw [show 2 * m - 2 - 1 = 2 * m - 3 by ring] at hjen
    have htriple :
        (∫ t0 in s, f d t0 ^ (2 * m - 2) * w t0) * A * A =
        ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
          (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2 := by
      have h2 : ∀ t0 t1 : ℝ,
          (∫ t2 in s, (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
          (f d t0 ^ (2 * m - 2) * w t0) * (f d t1 * w t1) * A := by
        intro t0 t1
        have hrew : (fun t2 => (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
            fun t2 => ((f d t0 ^ (2 * m - 2) * w t0) * (f d t1 * w t1)) * (f d t2 * w t2) := by
          ext t2; ring
        rw [hrew, MeasureTheory.integral_const_mul]
      have h1 : ∀ t0 : ℝ,
          (∫ t1 in s, ∫ t2 in s, (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
          (f d t0 ^ (2 * m - 2) * w t0) * A * A := by
        intro t0
        simp_rw [h2 t0]
        rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      simp_rw [h1]
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
    rw [hA_split, ← htriple]
    calc A ^ (2 * m - 2) * A * A
        ≤ ((∫ t in s, w t) ^ (2 * m - 3) * ∫ t0 in s, f d t0 ^ (2 * m - 2) * w t0) * A * A := by
          gcongr
      _ = (∫ t in s, w t) ^ (2 * m - 3) * ((∫ t0 in s, f d t0 ^ (2 * m - 2) * w t0) * A * A) := by
          ring
  have hswap :
      (∑ d ∈ D, ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
        (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
      ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
        (∑ d ∈ D, f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2 := by
    have h2_eq : ∀ d ∈ D, ∀ t0 t1 : ℝ,
        (∫ t2 in s, (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
        ((f d t0 ^ (2 * m - 2) * w t0) * (f d t1 * w t1)) * ∫ t2 in s, f d t2 * w t2 := by
      intro d _ t0 t1
      have hrew : (fun t2 => (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
          fun t2 => ((f d t0 ^ (2 * m - 2) * w t0) * (f d t1 * w t1)) * (f d t2 * w t2) := by
        ext t2; ring
      rw [hrew, MeasureTheory.integral_const_mul]
    have h1_eq : ∀ d ∈ D, ∀ t0 : ℝ,
        (∫ t1 in s, ∫ t2 in s, (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
        ((∫ t1 in s, f d t1 * w t1) * (∫ t2 in s, f d t2 * w t2)) * (f d t0 ^ (2 * m - 2) * w t0) := by
      intro d hd t0
      simp_rw [h2_eq d hd t0]
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring
    have hint_t0 : ∀ d ∈ D, MeasureTheory.IntegrableOn
        (fun t0 => ∫ t1 in s, ∫ t2 in s,
          (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) s := by
      intro d hd
      have : (fun t0 => ∫ t1 in s, ∫ t2 in s,
          (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
          fun t0 => ((∫ t1 in s, f d t1 * w t1) * (∫ t2 in s, f d t2 * w t2)) *
            (f d t0 ^ (2 * m - 2) * w t0) := funext (h1_eq d hd)
      rw [this]; exact (hfpw_int d hd).const_mul _
    rw [← MeasureTheory.integral_finsetSum D hint_t0]
    refine MeasureTheory.setIntegral_congr_fun hs fun t0 _ => ?_
    have hint_t1 : ∀ d ∈ D, MeasureTheory.IntegrableOn
        (fun t1 => ∫ t2 in s, (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) s := by
      intro d hd
      have : (fun t1 => ∫ t2 in s, (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
          fun t1 => ((f d t0 ^ (2 * m - 2) * w t0) * (∫ t2 in s, f d t2 * w t2)) *
            (f d t1 * w t1) := by
        ext t1; rw [h2_eq d hd t0 t1]; ring
      rw [this]; exact (hfw_int d hd).const_mul _
    rw [← MeasureTheory.integral_finsetSum D hint_t1]
    refine MeasureTheory.setIntegral_congr_fun hs fun t1 _ => ?_
    have hint_t2 : ∀ d ∈ D, MeasureTheory.IntegrableOn
        (fun t2 => (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) s := by
      intro d hd
      have : (fun t2 => (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) =
          fun t2 => ((f d t0 ^ (2 * m - 2) * w t0) * (f d t1 * w t1)) * (f d t2 * w t2) := by
        ext t2; ring
      rw [this]; exact (hfw_int d hd).const_mul _
    rw [← MeasureTheory.integral_finsetSum D hint_t2]
    refine MeasureTheory.setIntegral_congr_fun hs fun t2 _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  calc (∑ d ∈ D, (∫ t in s, f d t * w t) ^ (2 * m))
      ≤ ∑ d ∈ D, ((∫ t in s, w t) ^ (2 * m - 3) *
          ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
            (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2) :=
        Finset.sum_le_sum hsingle
    _ = (∫ t in s, w t) ^ (2 * m - 3) *
          ∑ d ∈ D, ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
            (f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (∫ t in s, w t) ^ (2 * m - 3) *
          ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
            (∑ d ∈ D, f d t0 ^ (2 * m - 2) * f d t1 * f d t2) * w t0 * w t1 * w t2 := by
        rw [hswap]

/-!
## Brique 3 (Mismatch #1) : `gCorrGZ` sur `u > 1`, intégrale translatée sur `[1, T]` et collapse `[1, T]^3`
-/

/-- Noyau de corrélation unité (`u ≤ 1`). -/
noncomputable def gCorrUnitB (X u : ℝ) : ℝ :=
  if u ≤ 1 / Real.log X then Real.log X
  else if u ≤ 1 then 1 / u
  else 1

/-- Noyau de corrélation complet `gCorrGZ` couvrant `u ≤ 1`, `1 < u ≤ 10` et `u > 10`. -/
noncomputable def gCorrGZB (X u : ℝ) : ℝ :=
  if u ≤ 1 / Real.log X then Real.log X
  else if u ≤ 10 then 1 / u
  else max 1 (Real.log (Real.log u))

private lemma log_gt_one_of_three_le {X : ℝ} (hX : 3 ≤ X) : 1 < Real.log X := by
  have : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_three hX
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this

private lemma gCorrUnitB_eq_log {X u : ℝ} (hu : u ≤ 1 / Real.log X) :
    gCorrUnitB X u = Real.log X := by
  simp only [gCorrUnitB, hu, ↓reduceIte]

private lemma gCorrUnitB_eq_one_div {X u : ℝ} (h1 : 1 / Real.log X < u) (h2 : u ≤ 1) :
    gCorrUnitB X u = 1 / u := by
  have h1' : ¬ u ≤ 1 / Real.log X := not_le.mpr h1
  simp only [gCorrUnitB, h1', h2, ↓reduceIte]

private lemma gCorrUnitB_eq_one {X u : ℝ} (h1 : 1 / Real.log X < u) (h2 : 1 < u) :
    gCorrUnitB X u = 1 := by
  have h1' : ¬ u ≤ 1 / Real.log X := not_le.mpr h1
  have h2' : ¬ u ≤ 1 := not_le.mpr h2
  simp only [gCorrUnitB, h1', h2', ↓reduceIte]

private lemma gCorrUnitB_pos {X u : ℝ} (hX : 3 ≤ X) : 0 < gCorrUnitB X u := by
  have hL : 0 < Real.log X := lt_trans zero_lt_one (log_gt_one_of_three_le hX)
  unfold gCorrUnitB; split_ifs with h1 h2
  · exact hL
  · exact div_pos one_pos (lt_of_lt_of_le (div_pos one_pos hL) (le_of_not_ge h1))
  · exact zero_lt_one

private lemma gCorrUnitB_le_log {X u : ℝ} (hX : 3 ≤ X) : gCorrUnitB X u ≤ Real.log X := by
  have hL1 : 1 < Real.log X := log_gt_one_of_three_le hX
  have hLpos : 0 < Real.log X := by linarith
  unfold gCorrUnitB; split_ifs with h1 h2
  · exact le_rfl
  · have hu : 1 / Real.log X < u := lt_of_not_ge h1
    rw [div_le_iff₀ (lt_trans (div_pos one_pos hLpos) hu)]
    have := (div_lt_iff₀ hLpos).mp hu
    linarith
  · exact hL1.le

private lemma gCorrGZB_pos {X u : ℝ} (hX : 3 ≤ X) : 0 < gCorrGZB X u := by
  have hL : 0 < Real.log X := lt_trans zero_lt_one (log_gt_one_of_three_le hX)
  unfold gCorrGZB; split_ifs with h1 h2
  · exact hL
  · exact div_pos one_pos (lt_of_lt_of_le (div_pos one_pos hL) (le_of_not_ge h1))
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Comparaison uniforme `gCorrGZB X u ≤ (2 + log (log X)) * gCorrUnitB X u` pour tout `u ≤ 2*X`. -/
theorem gCorrGZB_le_mul_gCorrUnitB {X u : ℝ} (hX : 3 ≤ X) (hu2 : u ≤ 2 * X) :
    gCorrGZB X u ≤ (2 + Real.log (Real.log X)) * gCorrUnitB X u := by
  have hL1 : 1 < Real.log X := log_gt_one_of_three_le hX
  have hLpos : 0 < Real.log X := by linarith
  have hll_pos : 0 < Real.log (Real.log X) := Real.log_pos hL1
  have hM1 : 1 ≤ 2 + Real.log (Real.log X) := by linarith
  by_cases h1 : u ≤ 1 / Real.log X
  · rw [gCorrUnitB_eq_log h1]
    have hg : gCorrGZB X u = Real.log X := by simp only [gCorrGZB, h1, ↓reduceIte]
    rw [hg]; nlinarith
  · replace h1 : 1 / Real.log X < u := lt_of_not_ge h1
    have h1' : ¬ u ≤ 1 / Real.log X := not_le.mpr h1
    by_cases h2 : u ≤ 1
    · rw [gCorrUnitB_eq_one_div h1 h2]
      have h10 : u ≤ 10 := by linarith
      have hg : gCorrGZB X u = 1 / u := by simp only [gCorrGZB, h1', h10, ↓reduceIte]
      rw [hg]
      have hu_pos : 0 < u := lt_trans (div_pos one_pos hLpos) h1
      have : 0 ≤ 1 / u := by positivity
      nlinarith
    · replace h2 : 1 < u := lt_of_not_ge h2
      rw [gCorrUnitB_eq_one h1 h2, mul_one]
      by_cases h10 : u ≤ 10
      · have hg : gCorrGZB X u = 1 / u := by simp only [gCorrGZB, h1', h10, ↓reduceIte]
        rw [hg]
        have hinv : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr h2.le
        linarith
      · replace h10 : 10 < u := lt_of_not_ge h10
        have h10' : ¬ u ≤ 10 := not_le.mpr h10
        have hg : gCorrGZB X u = max 1 (Real.log (Real.log u)) := by
          simp only [gCorrGZB, h1', h10', ↓reduceIte]
        rw [hg]
        refine max_le hM1 ?_
        have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
        have hlog_le : Real.log u ≤ 2 * Real.log X := by
          calc Real.log u ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hu2
            _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) (by linarith)
            _ ≤ Real.log X + Real.log X := by
                linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)]
            _ = 2 * Real.log X := by ring
        calc Real.log (Real.log u) ≤ Real.log (2 * Real.log X) := Real.log_le_log hlogu_pos hlog_le
          _ = Real.log 2 + Real.log (Real.log X) := Real.log_mul (by norm_num) hLpos.ne'
          _ ≤ 2 + Real.log (Real.log X) := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma gCorrGZB_le_of_one_lt {X u : ℝ} (hX : 3 ≤ X) (hu1 : 1 < u) (hu2 : u ≤ 2 * X) :
    gCorrGZB X u ≤ 2 + Real.log (Real.log X) := by
  have hL1 : 1 < Real.log X := log_gt_one_of_three_le hX
  have hinv1 : 1 / Real.log X < 1 := (div_lt_one (by linarith)).mpr hL1
  have h := gCorrGZB_le_mul_gCorrUnitB hX hu2
  rwa [gCorrUnitB_eq_one (lt_trans hinv1 hu1) hu1, mul_one] at h

private lemma measurable_gCorrUnitB (X : ℝ) : Measurable (gCorrUnitB X) := by
  unfold gCorrUnitB
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.div measurable_id) measurable_const

private lemma integrableOn_gCorrUnitB_rpow {X a γ c d : ℝ} (hX : 3 ≤ X) (hγ : 0 ≤ γ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (gCorrUnitB X |t - a|) ^ γ) (Set.Icc c d) := by
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc c d)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hmeas : Measurable (fun t : ℝ => (gCorrUnitB X |t - a|) ^ γ) :=
    ((measurable_gCorrUnitB X).comp ((measurable_id.sub measurable_const).norm)).pow_const γ
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable ((Real.log X) ^ γ) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (gCorrUnitB_pos hX).le γ)]
  exact Real.rpow_le_rpow (gCorrUnitB_pos hX).le (gCorrUnitB_le_log hX) hγ

private lemma integrableOn_gCorrUnitB_rpow_div {X a γ T : ℝ} (hX : 3 ≤ X) (hγ : 0 ≤ γ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (gCorrUnitB X |t - a|) ^ γ / (1 + t)) (Set.Icc 1 T) := by
  haveI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) T)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hmeas : Measurable (fun t : ℝ => (gCorrUnitB X |t - a|) ^ γ / (1 + t)) :=
    (((measurable_gCorrUnitB X).comp ((measurable_id.sub measurable_const).norm)).pow_const γ).div
      (measurable_const.add measurable_id)
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable ((Real.log X) ^ γ) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun t ht => ?_
  have ht1 : (1 : ℝ) ≤ 1 + t := by linarith [ht.1]
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (gCorrUnitB_pos hX).le γ) (by linarith))]
  exact (div_le_self (Real.rpow_nonneg (gCorrUnitB_pos hX).le γ) ht1).trans
    (Real.rpow_le_rpow (gCorrUnitB_pos hX).le (gCorrUnitB_le_log hX) hγ)

private lemma integral_gCorrUnitB_rpow_unit_le {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
      (∫ u in (0 : ℝ)..1, (gCorrUnitB X u) ^ γ) ≤
        C * (1 + Real.log (Real.log X)) * (Real.log X) ^ (max (γ - 1) 0) := by
  have hL_props : ∀ X : ℝ, 3 ≤ X →
      1 < Real.log X ∧ 1 ≤ 1 + Real.log (Real.log X) ∧
      (∫ u in (0 : ℝ)..1, (gCorrUnitB X u) ^ γ) =
        (Real.log X) ^ (γ - 1) + ∫ u in (1 / Real.log X)..1, u ^ (-γ) := by
    intro X hX
    set L := Real.log X
    have hL1 : 1 < L := log_gt_one_of_three_le hX
    have hLpos : 0 < L := by linarith
    have hinv_lt1 : 1 / L < 1 := (div_lt_one hLpos).mpr hL1
    refine ⟨hL1, by linarith [Real.log_pos hL1], ?_⟩
    have h1 : (∫ u in (0 : ℝ)..(1 / L), (gCorrUnitB X u) ^ γ) = L ^ (γ - 1) := by
      have hc : (∫ u in (0 : ℝ)..(1 / L), (gCorrUnitB X u) ^ γ) = ∫ _u in (0 : ℝ)..(1 / L), L ^ γ :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by positivity)] at hu
          exact congrArg (· ^ γ) (gCorrUnitB_eq_log hu.2)
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_div,
        ← Real.rpow_neg_one, ← Real.rpow_add hLpos]; congr 1; ring
    have h2 : (∫ u in (1 / L)..1, (gCorrUnitB X u) ^ γ) = ∫ u in (1 / L)..1, u ^ (-γ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => by
        rw [Set.uIoc_of_le hinv_lt1.le] at hu
        have hupos : 0 < u := lt_trans (div_pos one_pos hLpos) hu.1
        rw [gCorrUnitB_eq_one_div hu.1 hu.2, one_div, Real.inv_rpow hupos.le, Real.rpow_neg hupos.le])
    rw [← h1, ← h2]
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact (intervalIntegrable_const (c := L ^ γ)).congr fun u hu => by
        rw [Set.uIoc_of_le (by positivity)] at hu
        exact (congrArg (· ^ γ) (gCorrUnitB_eq_log hu.2)).symm
    · refine (ContinuousOn.intervalIntegrable (fun u hu => by
        rw [Set.uIcc_of_le hinv_lt1.le] at hu
        exact (Real.continuousAt_rpow_const u (-γ)
          (Or.inl (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hLpos) hu.1)))).continuousWithinAt)).congr fun u hu => by
        rw [Set.uIoc_of_le hinv_lt1.le] at hu
        have hupos : 0 < u := lt_trans (div_pos one_pos hLpos) hu.1
        rw [gCorrUnitB_eq_one_div hu.1 hu.2, one_div, Real.inv_rpow hupos.le, Real.rpow_neg hupos.le]
  by_cases hlt : γ < 1
  · refine ⟨1 / (1 - γ), by positivity, fun X hX => ?_⟩
    obtain ⟨hL1, h1log, hsplit⟩ := hL_props X hX
    have hLpos : 0 < Real.log X := by linarith
    rw [hsplit, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    have hpow : (1 / Real.log X) ^ (-γ + 1) = (Real.log X) ^ (γ - 1) := by
      rw [one_div, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le]; congr 1; ring
    rw [hpow, show -γ + 1 = 1 - γ by ring, max_eq_right (by linarith), Real.rpow_zero, mul_one]
    have h1g : 0 < 1 - γ := sub_pos.mpr hlt
    have hstep : (Real.log X) ^ (γ - 1) + (1 - (Real.log X) ^ (γ - 1)) / (1 - γ) ≤ 1 / (1 - γ) := by
      rw [← le_sub_iff_add_le]
      have hsub : 1 / (1 - γ) - (1 - (Real.log X) ^ (γ - 1)) / (1 - γ) =
          (Real.log X) ^ (γ - 1) / (1 - γ) := by ring
      rw [hsub, le_div_iff₀ h1g]
      nlinarith [Real.rpow_nonneg hLpos.le (γ - 1)]
    have hnn : 0 ≤ 1 / (1 - γ) := by positivity
    nlinarith
  · by_cases heq : γ = 1
    · subst heq
      refine ⟨1, zero_lt_one, fun X hX => ?_⟩
      obtain ⟨hL1, _, hsplit⟩ := hL_props X hX
      have hLpos : 0 < Real.log X := by linarith
      have hinv_lt1 : 1 / Real.log X < 1 := (div_lt_one hLpos).mpr hL1
      rw [hsplit, sub_self, Real.rpow_zero, one_mul, max_self, Real.rpow_zero, mul_one]
      have hconv : (∫ u in (1 / Real.log X)..1, u ^ (-(1 : ℝ))) = ∫ u in (1 / Real.log X)..1, u⁻¹ :=
        intervalIntegral.integral_congr fun u _ => Real.rpow_neg_one u
      have h0not : (0 : ℝ) ∉ Set.uIcc (1 / Real.log X) 1 := by
        rw [Set.uIcc_of_le hinv_lt1.le]; simp only [Set.mem_Icc, not_and_or, not_le]
        exact Or.inl (div_pos one_pos hLpos)
      rw [hconv, integral_inv h0not, div_eq_mul_inv, inv_div, div_one, one_mul]
    · have hgt : 1 < γ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      refine ⟨γ / (γ - 1), by positivity, fun X hX => ?_⟩
      obtain ⟨hL1, h1log, hsplit⟩ := hL_props X hX
      have hLpos : 0 < Real.log X := by linarith
      have hinv_lt1 : 1 / Real.log X < 1 := (div_lt_one hLpos).mpr hL1
      have h0not : (0 : ℝ) ∉ Set.uIcc (1 / Real.log X) 1 := by
        rw [Set.uIcc_of_le hinv_lt1.le]; simp only [Set.mem_Icc, not_and_or, not_le]
        exact Or.inl (div_pos one_pos hLpos)
      rw [hsplit, integral_rpow (Or.inr ⟨by linarith, h0not⟩), Real.one_rpow]
      have hpow : (1 / Real.log X) ^ (-γ + 1) = (Real.log X) ^ (γ - 1) := by
        rw [one_div, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le]; congr 1; ring
      rw [hpow, show -γ + 1 = 1 - γ by ring, max_eq_left (by linarith)]
      have hden : 0 < γ - 1 := sub_pos.mpr hgt
      have hrew : (1 - (Real.log X) ^ (γ - 1)) / (1 - γ) =
          ((Real.log X) ^ (γ - 1) - 1) / (γ - 1) := by
        rw [div_eq_div_iff (by linarith) hden.ne']; ring
      rw [hrew]
      have hstep : (Real.log X) ^ (γ - 1) + ((Real.log X) ^ (γ - 1) - 1) / (γ - 1) ≤
          γ / (γ - 1) * (Real.log X) ^ (γ - 1) := by
        have h1 : ((Real.log X) ^ (γ - 1) - 1) / (γ - 1) ≤ (Real.log X) ^ (γ - 1) / (γ - 1) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        have h2 : (Real.log X) ^ (γ - 1) + (Real.log X) ^ (γ - 1) / (γ - 1) =
            γ / (γ - 1) * (Real.log X) ^ (γ - 1) := by field_simp [hden.ne']; ring
        linarith
      have hnn : 0 ≤ γ / (γ - 1) * (Real.log X) ^ (γ - 1) := by positivity
      calc (Real.log X) ^ (γ - 1) + ((Real.log X) ^ (γ - 1) - 1) / (γ - 1)
          ≤ γ / (γ - 1) * (Real.log X) ^ (γ - 1) := hstep
        _ ≤ γ / (γ - 1) * (1 + Real.log (Real.log X)) * (Real.log X) ^ (γ - 1) := by nlinarith

private lemma integral_one_div_one_add_le {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Set.Icc (1 : ℝ) T, (1 : ℝ) / (1 + t)) ≤ Real.log (1 + T) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have heq : (∫ t in (1 : ℝ)..T, (1 : ℝ) / (1 + t)) = ∫ u in (2 : ℝ)..(1 + T), u⁻¹ := by
    have h1 := intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) (1 : ℝ) (a := 1) (b := T)
    simpa [one_div, show (1 : ℝ) + 1 = 2 by norm_num] using h1
  rw [heq]
  have h0not : (0 : ℝ) ∉ Set.uIcc (2 : ℝ) (1 + T) := by
    rw [Set.uIcc_of_le (by linarith)]; simp only [Set.mem_Icc, not_and_or, not_le]
    exact Or.inl (by norm_num)
  rw [integral_inv h0not, Real.log_div (by linarith) (by norm_num)]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Borne uniforme de l'intégrale translatée sur `[1, T]` pour tout centre `a : ℝ` (sans cas limites). -/
theorem integral_shifted_gCorrUnitB_div_le {X T a γ : ℝ} (hX : 3 ≤ X) (hT1 : 1 ≤ T) (hTX : T ≤ X)
    (hγ : 0 ≤ γ) :
    (∫ t in Set.Icc (1 : ℝ) T, (gCorrUnitB X |t - a|) ^ γ / (1 + t)) ≤
      2 * Real.log X + 2 * ∫ u in (0 : ℝ)..1, (gCorrUnitB X u) ^ γ := by
  have hint_lhs := integrableOn_gCorrUnitB_rpow_div (X := X) (a := a) (γ := γ) (T := T) hX hγ
  have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ => (1 : ℝ) / (1 + t)) (Set.Icc 1 T) :=
    ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun t ht => by linarith [ht.1])
  have hint2 : MeasureTheory.IntegrableOn
      ((Set.Icc (a - 1) (a + 1)).indicator (fun t : ℝ => (gCorrUnitB X |t - a|) ^ γ)) (Set.Icc 1 T) :=
    (integrableOn_gCorrUnitB_rpow hX hγ).indicator measurableSet_Icc
  have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T,
      (gCorrUnitB X |t - a|) ^ γ / (1 + t) ≤
        (1 : ℝ) / (1 + t) +
          (Set.Icc (a - 1) (a + 1)).indicator (fun t => (gCorrUnitB X |t - a|) ^ γ) t := by
    intro t ht
    by_cases hmem : t ∈ Set.Icc (a - 1) (a + 1)
    · simp only [Set.indicator, hmem, ↓reduceIte]
      have ht1 : (1 : ℝ) ≤ 1 + t := by linarith [ht.1]
      have hdiv : (gCorrUnitB X |t - a|) ^ γ / (1 + t) ≤ (gCorrUnitB X |t - a|) ^ γ :=
        div_le_self (Real.rpow_nonneg (gCorrUnitB_pos (u := |t - a|) hX).le γ) ht1
      have hpos : (0 : ℝ) ≤ 1 / (1 + t) := by positivity
      linarith
    · simp only [Set.indicator, hmem, ↓reduceIte, add_zero]
      have habs : 1 < |t - a| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hL1 : 1 < Real.log X := log_gt_one_of_three_le hX
      have hinv1 : 1 / Real.log X < 1 := (div_lt_one (by linarith)).mpr hL1
      rw [gCorrUnitB_eq_one (lt_trans hinv1 habs) habs, Real.one_rpow]
  have hint12 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (1 : ℝ) / (1 + t) +
        (Set.Icc (a - 1) (a + 1)).indicator (fun t => (gCorrUnitB X |t - a|) ^ γ) t)
      (Set.Icc 1 T) := hint1.add hint2
  have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint12 measurableSet_Icc hpt
  rw [MeasureTheory.integral_add hint1 hint2] at hmono
  have hterm1 : (∫ t in Set.Icc (1 : ℝ) T, (1 : ℝ) / (1 + t)) ≤ 2 * Real.log X := by
    calc (∫ t in Set.Icc (1 : ℝ) T, (1 : ℝ) / (1 + t))
        ≤ Real.log (1 + T) := integral_one_div_one_add_le hT1
      _ ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log X := by
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)]
  have hterm2 :
      (∫ t in Set.Icc (1 : ℝ) T,
        (Set.Icc (a - 1) (a + 1)).indicator (fun t => (gCorrUnitB X |t - a|) ^ γ) t) ≤
      2 * ∫ u in (0 : ℝ)..1, (gCorrUnitB X u) ^ γ := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hsub : (∫ t in Set.Icc (1 : ℝ) T ∩ Set.Icc (a - 1) (a + 1), (gCorrUnitB X |t - a|) ^ γ) ≤
        ∫ t in Set.Icc (a - 1) (a + 1), (gCorrUnitB X |t - a|) ^ γ :=
      MeasureTheory.setIntegral_mono_set (integrableOn_gCorrUnitB_rpow hX hγ)
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (gCorrUnitB_pos hX).le γ)
        (Filter.Eventually.of_forall fun _ h => h.2)
    refine hsub.trans_eq ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => (gCorrUnitB X |u|) ^ γ) a (a := a - 1) (b := a + 1)
    rw [show a - 1 - a = -1 by ring, show a + 1 - a = 1 by ring] at hshift
    rw [hshift]
    have hi1 : IntervalIntegrable (fun u : ℝ => (gCorrUnitB X |u|) ^ γ) MeasureTheory.volume (-1) 0 := by
      have h := integrableOn_gCorrUnitB_rpow (X := X) (a := 0) (γ := γ) (c := -1) (d := 0) hX hγ
      simp only [sub_zero] at h
      exact ⟨h.mono_set Set.Ioc_subset_Icc_self, by
        rw [Set.Ioc_eq_empty (by norm_num)]; exact MeasureTheory.integrableOn_empty⟩
    have hi2 : IntervalIntegrable (fun u : ℝ => (gCorrUnitB X |u|) ^ γ) MeasureTheory.volume 0 1 := by
      have h := integrableOn_gCorrUnitB_rpow (X := X) (a := 0) (γ := γ) (c := 0) (d := 1) hX hγ
      simp only [sub_zero] at h
      exact ⟨h.mono_set Set.Ioc_subset_Icc_self, by
        rw [Set.Ioc_eq_empty (by norm_num)]; exact MeasureTheory.integrableOn_empty⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hsym : (∫ u in (-1 : ℝ)..0, (gCorrUnitB X |u|) ^ γ) = ∫ u in (0 : ℝ)..1, (gCorrUnitB X |u|) ^ γ := by
      have hneg := intervalIntegral.integral_comp_neg (fun u : ℝ => (gCorrUnitB X |u|) ^ γ)
        (a := (-1 : ℝ)) (b := (0 : ℝ))
      simpa [abs_neg] using hneg
    have hpos_int : (∫ u in (0 : ℝ)..1, (gCorrUnitB X |u|) ^ γ) = ∫ u in (0 : ℝ)..1, (gCorrUnitB X u) ^ γ :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le zero_le_one] at hu
        rw [abs_of_nonneg hu.1]
    rw [hsym, hpos_int]; ring
  linarith

private lemma rpow_mul_rpow_le_add {x y α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    x ^ α * y ^ β ≤ x ^ (α + β) + y ^ (α + β) := by
  rcases le_total x y with hxy | hyx
  · have h1 : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx hxy hα
    calc x ^ α * y ^ β ≤ y ^ α * y ^ β := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy β)
      _ = y ^ (α + β) := by
          rcases hy.eq_or_lt with rfl | hypos
          · rcases hα.eq_or_lt with rfl | hαpos
            · simp
            · rw [Real.zero_rpow hαpos.ne', zero_mul, Real.zero_rpow (by linarith)]
          · exact (Real.rpow_add hypos α β).symm
      _ ≤ x ^ (α + β) + y ^ (α + β) := le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · have h1 : y ^ β ≤ x ^ β := Real.rpow_le_rpow hy hyx hβ
    calc x ^ α * y ^ β ≤ x ^ α * x ^ β := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx α)
      _ = x ^ (α + β) := by
          rcases hx.eq_or_lt with rfl | hxpos
          · rcases hβ.eq_or_lt with rfl | hβpos
            · simp
            · rw [Real.zero_rpow hβpos.ne', mul_zero, Real.zero_rpow (by linarith)]
          · exact (Real.rpow_add hxpos α β).symm
      _ ≤ x ^ (α + β) + y ^ (α + β) := le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private lemma two_add_log_rpow_le_rpow_half {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > 0, ∀ L : ℝ, 1 ≤ L → (2 + Real.log L) ^ p ≤ C * L ^ ((1 : ℝ) / 2) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · refine ⟨1, zero_lt_one, fun L hL => ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hL (by norm_num)
  · set η : ℝ := 1 / (2 * p)
    have hη : 0 < η := by positivity
    refine ⟨(2 + 2 * p) ^ p, by positivity, fun L hL => ?_⟩
    have hLpos : 0 < L := by linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos η)
    rw [Real.log_rpow hLpos] at hlog
    have hlog_le : Real.log L ≤ (2 * p) * L ^ η := by
      have h1 : η * Real.log L ≤ L ^ η := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * p)
      have hlhs : (2 * p) * (η * Real.log L) = Real.log L := by
        dsimp only [η]; field_simp [hp_pos.ne']
      linarith
    have h1le : 1 ≤ L ^ η := Real.one_le_rpow hL hη.le
    have hsum : 2 + Real.log L ≤ (2 + 2 * p) * L ^ η := by linarith
    calc (2 + Real.log L) ^ p ≤ ((2 + 2 * p) * L ^ η) ^ p :=
          Real.rpow_le_rpow (by linarith [Real.log_nonneg hL]) hsum hp_pos.le
      _ = (2 + 2 * p) ^ p * (L ^ η) ^ p := Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _)
      _ = (2 + 2 * p) ^ p * L ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hLpos.le]; congr 2; dsimp only [η]; field_simp [hp_pos.ne']

/-- Marge stricte `≥ 1/2` de l'exposant de la queue `[1, T]^3` sous `2m² - m + 1`
pour tout `m > (1 + √5)/2`. -/
private lemma tail_exponent_margin {m : ℝ} (hm : (1 + Real.sqrt 5) / 2 < m) :
    (2 * m - 3) + ((m - 1) ^ 2 + 1 / 2) + 1 + max 1 (m - 2) + max 1 (m - 3 / 2) + 1 / 2
    ≤ 2 * m ^ 2 - m + 1 := by
  have hm2 : 1 < m ^ 2 - m := by
    have h1 : Real.sqrt 5 < 2 * m - 1 := by linarith
    have hsq : (Real.sqrt 5) ^ 2 < (2 * m - 1) ^ 2 := by nlinarith [Real.sqrt_nonneg 5]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    nlinarith
  rcases max_choice 1 (m - 2) with h1 | h1 <;>
  rcases max_choice 1 (m - 3 / 2) with h2 | h2 <;>
  rw [h1, h2]
  · linarith
  · nlinarith [sq_nonneg (m - 1)]
  · nlinarith [sq_nonneg (m - 1)]
  · nlinarith [sq_nonneg (m - 3 / 2)]

/-- Spécialisation à 3 décalages `(2m - 2, 1, 1)` de `GZMasterAtoms.harper_loop_assembly` sur `[1, X]`. -/
def ShiftedMoments3TailBound (classSupport : ℝ → Finset ℕ) (L8 : ℕ → ℝ → ℂ) (m : ℝ) : Prop :=
  ∃ C0 > 0, ∀ (X : ℝ), 3 ≤ X → ∀ t0 t1 t2 : ℝ,
    1 ≤ t0 → t0 ≤ X → 1 ≤ t1 → t1 ≤ X → 1 ≤ t2 → t2 ≤ X →
    (∑ d0 ∈ classSupport X,
      ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖)
    ≤ C0 * X * (Real.log X) ^ ((m - 1) ^ 2 + 1 / 2) *
      (gCorrGZB X (2 * t0)) ^ (m ^ 2 - m) *
      (gCorrGZB X (2 * t1)) ^ ((3 : ℝ) / 4) *
      (gCorrGZB X (2 * t2)) ^ ((3 : ℝ) / 4) *
      (gCorrGZB X |t0 - t1| * gCorrGZB X (t0 + t1)) ^ (m - 1) *
      (gCorrGZB X |t0 - t2| * gCorrGZB X (t0 + t2)) ^ (m - 1) *
      (gCorrGZB X |t1 - t2| * gCorrGZB X (t1 + t2)) ^ ((1 : ℝ) / 2)

set_option maxHeartbeats 800000 in
/-- Borne complète de la queue `[1, T]` (`1 ≤ T ≤ X`, `3 ≤ X`, `m > (1 + √5)/2`) :
absorbe tous les facteurs `u > 1` (`1/u` et `log log u`) de `gCorrGZ` dans `C · X · (log X)^(2m² - m + 1)`. -/
theorem tail_moment_k2_of_shifted3
    {classSupport : ℝ → Finset ℕ} {classLHalf L8 : ℕ → ℝ → ℂ} {m : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m)
    (hshift : ShiftedMoments3TailBound classSupport L8 m)
    (hlift : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ t : ℝ, ‖classLHalf d0 t‖ ≤ 4 * ‖L8 d0 t‖)
    (hcont : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, Continuous (fun t => ‖L8 d0 t‖)) :
    ∃ C > 0, ∀ (X T : ℝ), 3 ≤ X → 1 ≤ T → T ≤ X →
      (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) ≤
        C * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
  have hm32 : (3 : ℝ) / 2 < m := by
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨C0, hC0, hsh⟩ := hshift
  obtain ⟨C1, hC1, hint1_u⟩ := integral_gCorrUnitB_rpow_unit_le (γ := m - 1) (by linarith)
  obtain ⟨C2, hC2, hint2_u⟩ := integral_gCorrUnitB_rpow_unit_le (γ := m - 1 / 2) (by linarith)
  have hpM_nn : 0 ≤ m ^ 2 + 3 * m + 1 / 2 := by nlinarith
  obtain ⟨CM, hCM, hMbound⟩ := two_add_log_rpow_le_rpow_half hpM_nn
  refine ⟨4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * CM,
    by positivity, fun X T hX hT1 hTX => ?_⟩
  have hXpos : 0 < X := by linarith
  set L : ℝ := Real.log X
  have hL1 : 1 < L := log_gt_one_of_three_le hX
  have hLpos : 0 < L := by linarith
  set M : ℝ := 2 + Real.log L
  have hM1 : 1 ≤ M := by linarith [Real.log_pos hL1]
  have hMpos : 0 < M := by linarith
  have h1log_nn : 0 ≤ 1 + Real.log L := by linarith [Real.log_pos hL1]
  let w : ℝ → ℝ := fun t => 1 / (1 + t)
  have hw_nn : ∀ t ∈ Set.Icc (1 : ℝ) T, 0 ≤ w t := fun t ht => by
    show (0 : ℝ) ≤ 1 / (1 + t)
    exact div_nonneg zero_le_one (by linarith [ht.1])
  have hw_cont : ContinuousOn w (Set.Icc 1 T) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht => by linarith [ht.1]
  have hw_int : MeasureTheory.IntegrableOn w (Set.Icc 1 T) := hw_cont.integrableOn_Icc
  rcases hT1.eq_or_lt with rfl | hTgt1
  · have hzero : ∀ d0 ∈ classSupport X,
        (∫ t in Set.Icc (1 : ℝ) 1, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m) = 0 := by
      intro d0 _
      rw [Set.Icc_self, MeasureTheory.Measure.restrict_eq_zero.mpr Real.volume_singleton,
        MeasureTheory.integral_zero_measure, Real.zero_rpow (by linarith)]
    rw [Finset.sum_eq_zero hzero]; positivity
  · have hW_pos : 0 < ∫ t in Set.Icc (1 : ℝ) T, w t := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hTgt1.le]
      have hheq : (∫ t in (1 : ℝ)..T, w t) = ∫ u in (2 : ℝ)..(1 + T), u⁻¹ := by
        have h1 := intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) (1 : ℝ) (a := 1) (b := T)
        simpa [w, one_div, show (1 : ℝ) + 1 = 2 by norm_num] using h1
      rw [hheq]
      have h0not : (0 : ℝ) ∉ Set.uIcc (2 : ℝ) (1 + T) := by
        rw [Set.uIcc_of_le (by linarith)]; simp only [Set.mem_Icc, not_and_or, not_le]
        exact Or.inl (by norm_num)
      rw [integral_inv h0not]
      exact Real.log_pos ((one_lt_div (by norm_num)).mpr (by linarith))
    have hW_le : (∫ t in Set.Icc (1 : ℝ) T, w t) ≤ 2 * L := by
      calc (∫ t in Set.Icc (1 : ℝ) T, w t) ≤ Real.log (1 + T) := integral_one_div_one_add_le hT1
        _ ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + L := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * L := by
            linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)]
    have hfw_int : ∀ d0 ∈ classSupport X,
        MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖ * w t) (Set.Icc 1 T) := fun d0 hd0 =>
      ((hcont X hX d0 hd0).continuousOn.mul hw_cont).integrableOn_Icc
    have hfpw_int : ∀ d0 ∈ classSupport X,
        MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖ ^ (2 * m - 2) * w t) (Set.Icc 1 T) := by
      intro d0 hd0
      have hc : Continuous (fun t => ‖L8 d0 t‖ ^ (2 * m - 2)) :=
        (hcont X hX d0 hd0).rpow_const fun _ => Or.inr (by linarith)
      exact (hc.continuousOn.mul hw_cont).integrableOn_Icc
    have hlift_sum :
        (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) ≤
        4 ^ (2 * m) * ∑ d0 ∈ classSupport X, (∫ t in Set.Icc (1 : ℝ) T, ‖L8 d0 t‖ * w t) ^ (2 * m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d0 hd0 => ?_
      by_cases hint_cl : MeasureTheory.IntegrableOn (fun t => ‖classLHalf d0 t‖ / (1 + t)) (Set.Icc 1 T)
      · have hle_int : (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ≤
            4 * ∫ t in Set.Icc (1 : ℝ) T, ‖L8 d0 t‖ * w t := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_mono_on hint_cl ((hfw_int d0 hd0).const_mul 4)
            measurableSet_Icc fun t ht => ?_
          have h1t : 0 < 1 + t := by linarith [ht.1]
          calc ‖classLHalf d0 t‖ / (1 + t) ≤ (4 * ‖L8 d0 t‖) / (1 + t) :=
                div_le_div_of_nonneg_right (hlift X hX d0 hd0 t) h1t.le
            _ = 4 * (‖L8 d0 t‖ * w t) := by dsimp only [w]; ring
        have hnn_cl : 0 ≤ ∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t) :=
          MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t ht =>
            div_nonneg (norm_nonneg _) (by linarith [ht.1])
        calc (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)
            ≤ (4 * ∫ t in Set.Icc (1 : ℝ) T, ‖L8 d0 t‖ * w t) ^ (2 * m) :=
              Real.rpow_le_rpow hnn_cl hle_int (by linarith)
          _ = 4 ^ (2 * m) * (∫ t in Set.Icc (1 : ℝ) T, ‖L8 d0 t‖ * w t) ^ (2 * m) :=
              Real.mul_rpow (by norm_num) (MeasureTheory.setIntegral_nonneg measurableSet_Icc
                fun t ht => mul_nonneg (norm_nonneg _) (hw_nn t ht))
      · rw [MeasureTheory.integral_undef hint_cl, Real.zero_rpow (by linarith)]
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Icc
            fun t ht => mul_nonneg (norm_nonneg _) (hw_nn t ht)) _)
    have hred := sum_rpow_integral_le_triple_shifted (classSupport X) measurableSet_Icc hm32.le
      (fun _ _ _ _ => norm_nonneg _) hw_nn hw_int hfw_int hfpw_int hW_pos
    set K0 : ℝ := C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) * M ^ (m ^ 2 + 3 * m - 3 / 2)
    have hK0_nn : 0 ≤ K0 := by positivity
    set B2 : ℝ := (4 + 4 * C2) * M * L ^ (max 1 (m - 3 / 2))
    set B1 : ℝ := (2 + 2 * C1) * M * L ^ (max 1 (m - 2))
    have hB2_nn : 0 ≤ B2 := by positivity
    have hB1_nn : 0 ≤ B1 := by positivity
    have hint_g2_bound : ∀ a : ℝ,
        (∫ t in Set.Icc (1 : ℝ) T, (gCorrUnitB X |t - a|) ^ (m - 1 / 2) * w t) ≤
          (2 + 2 * C2) * M * L ^ (max 1 (m - 3 / 2)) := by
      intro a
      have heq : (fun t => (gCorrUnitB X |t - a|) ^ (m - 1 / 2) * w t) =
          fun t => (gCorrUnitB X |t - a|) ^ (m - 1 / 2) / (1 + t) := by
        ext t; dsimp only [w]; ring
      rw [heq]
      have h1 := integral_shifted_gCorrUnitB_div_le hX hT1 hTX (by linarith : 0 ≤ m - 1 / 2) (a := a)
      have h2 := hint2_u X hX
      have hL_le : L ≤ L ^ (max 1 (m - 3 / 2)) := by
        conv_lhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le (le_max_left _ _)
      have hL2_le : L ^ (max (m - 1 / 2 - 1) 0) ≤ L ^ (max 1 (m - 3 / 2)) := by
        refine Real.rpow_le_rpow_of_exponent_le hL1.le ?_
        rw [show m - 1 / 2 - 1 = m - 3 / 2 by ring]
        exact max_le (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))
      have h1logM : 1 + Real.log L ≤ M := by dsimp only [M]; linarith
      have h2L : 2 * L ≤ 2 * M * L ^ (max 1 (m - 3 / 2)) := by
        calc 2 * L ≤ 2 * L ^ (max 1 (m - 3 / 2)) := by linarith
          _ ≤ 2 * M * L ^ (max 1 (m - 3 / 2)) := by
              nlinarith [Real.rpow_nonneg hLpos.le (max 1 (m - 3 / 2))]
      have h2C2 : 2 * (C2 * (1 + Real.log L) * L ^ (max (m - 1 / 2 - 1) 0)) ≤
          2 * C2 * M * L ^ (max 1 (m - 3 / 2)) := by
        calc 2 * (C2 * (1 + Real.log L) * L ^ (max (m - 1 / 2 - 1) 0))
            ≤ 2 * (C2 * M * L ^ (max 1 (m - 3 / 2))) := by gcongr
          _ = 2 * C2 * M * L ^ (max 1 (m - 3 / 2)) := by ring
      linarith
    have hint_g1_bound : ∀ a : ℝ,
        (∫ t in Set.Icc (1 : ℝ) T, (gCorrUnitB X |t - a|) ^ (m - 1) * w t) ≤ B1 := by
      intro a
      have heq : (fun t => (gCorrUnitB X |t - a|) ^ (m - 1) * w t) =
          fun t => (gCorrUnitB X |t - a|) ^ (m - 1) / (1 + t) := by
        ext t; dsimp only [w]; ring
      rw [heq]
      have h1 := integral_shifted_gCorrUnitB_div_le hX hT1 hTX (by linarith : 0 ≤ m - 1) (a := a)
      have h2 := hint1_u X hX
      have hL_le : L ≤ L ^ (max 1 (m - 2)) := by
        conv_lhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le (le_max_left _ _)
      have hL1_le : L ^ (max (m - 1 - 1) 0) ≤ L ^ (max 1 (m - 2)) := by
        refine Real.rpow_le_rpow_of_exponent_le hL1.le ?_
        rw [show m - 1 - 1 = m - 2 by ring]
        exact max_le (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))
      have h1logM : 1 + Real.log L ≤ M := by dsimp only [M]; linarith
      have h2L : 2 * L ≤ 2 * M * L ^ (max 1 (m - 2)) := by
        calc 2 * L ≤ 2 * L ^ (max 1 (m - 2)) := by linarith
          _ ≤ 2 * M * L ^ (max 1 (m - 2)) := by
              nlinarith [Real.rpow_nonneg hLpos.le (max 1 (m - 2))]
      have h2C1 : 2 * (C1 * (1 + Real.log L) * L ^ (max (m - 1 - 1) 0)) ≤
          2 * C1 * M * L ^ (max 1 (m - 2)) := by
        calc 2 * (C1 * (1 + Real.log L) * L ^ (max (m - 1 - 1) 0))
            ≤ 2 * (C1 * M * L ^ (max 1 (m - 2))) := by gcongr
          _ = 2 * C1 * M * L ^ (max 1 (m - 2)) := by ring
      dsimp only [B1]; linarith
    have hpt_triple : ∀ t0 ∈ Set.Icc (1 : ℝ) T, ∀ t1 ∈ Set.Icc (1 : ℝ) T, ∀ t2 ∈ Set.Icc (1 : ℝ) T,
        (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
          w t0 * w t1 * w t2 ≤
        K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) *
          (((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) * w t2) := by
      intro t0 ht0 t1 ht1 t2 ht2
      have hsh0 := hsh X hX t0 t1 t2 ht0.1 (ht0.2.trans hTX) ht1.1 (ht1.2.trans hTX)
        ht2.1 (ht2.2.trans hTX)
      have hg2t0 : gCorrGZB X (2 * t0) ≤ M :=
        gCorrGZB_le_of_one_lt hX (by linarith [ht0.1]) (by linarith [ht0.2, hTX])
      have hg2t1 : gCorrGZB X (2 * t1) ≤ M :=
        gCorrGZB_le_of_one_lt hX (by linarith [ht1.1]) (by linarith [ht1.2, hTX])
      have hg2t2 : gCorrGZB X (2 * t2) ≤ M :=
        gCorrGZB_le_of_one_lt hX (by linarith [ht2.1]) (by linarith [ht2.2, hTX])
      have hgp01 : gCorrGZB X (t0 + t1) ≤ M :=
        gCorrGZB_le_of_one_lt hX (by linarith [ht0.1, ht1.1]) (by linarith [ht0.2, ht1.2, hTX])
      have hgp02 : gCorrGZB X (t0 + t2) ≤ M :=
        gCorrGZB_le_of_one_lt hX (by linarith [ht0.1, ht2.1]) (by linarith [ht0.2, ht2.2, hTX])
      have hgp12 : gCorrGZB X (t1 + t2) ≤ M :=
        gCorrGZB_le_of_one_lt hX (by linarith [ht1.1, ht2.1]) (by linarith [ht1.2, ht2.2, hTX])
      have hgm01 : gCorrGZB X |t0 - t1| ≤ M * gCorrUnitB X |t0 - t1| :=
        gCorrGZB_le_mul_gCorrUnitB hX (abs_le.mpr ⟨by linarith [ht0.1, ht1.2, hTX],
          by linarith [ht0.2, ht1.1, hTX]⟩)
      have hgm02 : gCorrGZB X |t0 - t2| ≤ M * gCorrUnitB X |t0 - t2| :=
        gCorrGZB_le_mul_gCorrUnitB hX (abs_le.mpr ⟨by linarith [ht0.1, ht2.2, hTX],
          by linarith [ht0.2, ht2.1, hTX]⟩)
      have hgm12 : gCorrGZB X |t1 - t2| ≤ M * gCorrUnitB X |t1 - t2| :=
        gCorrGZB_le_mul_gCorrUnitB hX (abs_le.mpr ⟨by linarith [ht1.1, ht2.2, hTX],
          by linarith [ht1.2, ht2.1, hTX]⟩)
      have hM_comb :
          M ^ (m ^ 2 - m) * M ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4) *
          (M * M) ^ (m - 1) * (M * M) ^ (m - 1) * (M * M) ^ ((1 : ℝ) / 2) =
          M ^ (m ^ 2 + 3 * m - 3 / 2) := by
        have hMM : M * M = M ^ (2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one M]
          rw [← Real.rpow_add hMpos]; norm_num
        rw [hMM]
        repeat rw [← Real.rpow_mul hMpos.le]
        repeat rw [← Real.rpow_add hMpos]
        congr 1; ring
      have hsplit_g : (gCorrUnitB X |t0 - t2|) ^ (m - 1) * (gCorrUnitB X |t1 - t2|) ^ ((1 : ℝ) / 2) ≤
          (gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2) := by
        have h := rpow_mul_rpow_le_add (x := gCorrUnitB X |t0 - t2|)
          (y := gCorrUnitB X |t1 - t2|) (α := m - 1) (β := (1 : ℝ) / 2)
          (gCorrUnitB_pos (u := |t0 - t2|) hX).le (gCorrUnitB_pos (u := |t1 - t2|) hX).le
          (by linarith : (0 : ℝ) ≤ m - 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [show m - 1 + (1 : ℝ) / 2 = m - 1 / 2 by ring] at h
      have hcore_pt :
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) ≤
          K0 * (gCorrUnitB X |t0 - t1|) ^ (m - 1) *
            ((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) := by
        have h1 :
            C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
              (gCorrGZB X (2 * t0)) ^ (m ^ 2 - m) *
              (gCorrGZB X (2 * t1)) ^ ((3 : ℝ) / 4) *
              (gCorrGZB X (2 * t2)) ^ ((3 : ℝ) / 4) *
              (gCorrGZB X |t0 - t1| * gCorrGZB X (t0 + t1)) ^ (m - 1) *
              (gCorrGZB X |t0 - t2| * gCorrGZB X (t0 + t2)) ^ (m - 1) *
              (gCorrGZB X |t1 - t2| * gCorrGZB X (t1 + t2)) ^ ((1 : ℝ) / 2) ≤
            C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
              M ^ (m ^ 2 - m) * M ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4) *
              ((M * gCorrUnitB X |t0 - t1|) * M) ^ (m - 1) *
              ((M * gCorrUnitB X |t0 - t2|) * M) ^ (m - 1) *
              ((M * gCorrUnitB X |t1 - t2|) * M) ^ ((1 : ℝ) / 2) := by
          have hg0 := (gCorrGZB_pos (u := 2 * t0) hX).le
          have hg1 := (gCorrGZB_pos (u := 2 * t1) hX).le
          have hg2 := (gCorrGZB_pos (u := 2 * t2) hX).le
          have hgp0 := (gCorrGZB_pos (u := t0 + t1) hX).le
          have hgp1 := (gCorrGZB_pos (u := t0 + t2) hX).le
          have hgp2 := (gCorrGZB_pos (u := t1 + t2) hX).le
          have hgm0 := (gCorrGZB_pos (u := |t0 - t1|) hX).le
          have hgm1 := (gCorrGZB_pos (u := |t0 - t2|) hX).le
          have hgm2 := (gCorrGZB_pos (u := |t1 - t2|) hX).le
          have hm2m : 0 ≤ m ^ 2 - m := by
            rw [show m ^ 2 - m = m * (m - 1) by ring]
            exact mul_nonneg (by linarith) (by linarith)
          have hm1 : 0 ≤ m - 1 := by linarith
          have hnnL : 0 ≤ C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) :=
            mul_nonneg (mul_nonneg hC0.le hXpos.le) (Real.rpow_nonneg hLpos.le _)
          have n0 : 0 ≤ M ^ (m ^ 2 - m) := Real.rpow_nonneg hMpos.le _
          have n1 : 0 ≤ M ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hMpos.le _
          have n01 : 0 ≤ ((M * gCorrUnitB X |t0 - t1|) * M) ^ (m - 1) :=
            Real.rpow_nonneg (mul_nonneg (mul_nonneg hMpos.le
              (gCorrUnitB_pos (u := |t0 - t1|) hX).le) hMpos.le) _
          have n02 : 0 ≤ ((M * gCorrUnitB X |t0 - t2|) * M) ^ (m - 1) :=
            Real.rpow_nonneg (mul_nonneg (mul_nonneg hMpos.le
              (gCorrUnitB_pos (u := |t0 - t2|) hX).le) hMpos.le) _
          have e0 := Real.rpow_le_rpow hg0 hg2t0 hm2m
          have e1 := Real.rpow_le_rpow hg1 hg2t1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have e2 := Real.rpow_le_rpow hg2 hg2t2 (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have e01 := Real.rpow_le_rpow (mul_nonneg hgm0 hgp0)
            (mul_le_mul hgm01 hgp01 hgp0 (mul_nonneg hMpos.le
              (gCorrUnitB_pos (u := |t0 - t1|) hX).le)) hm1
          have e02 := Real.rpow_le_rpow (mul_nonneg hgm1 hgp1)
            (mul_le_mul hgm02 hgp02 hgp1 (mul_nonneg hMpos.le
              (gCorrUnitB_pos (u := |t0 - t2|) hX).le)) hm1
          have e12 := Real.rpow_le_rpow (mul_nonneg hgm2 hgp2)
            (mul_le_mul hgm12 hgp12 hgp2 (mul_nonneg hMpos.le
              (gCorrUnitB_pos (u := |t1 - t2|) hX).le)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have c0 := mul_le_mul le_rfl e0 (Real.rpow_nonneg hg0 _) hnnL
          have c1 := mul_le_mul c0 e1 (Real.rpow_nonneg hg1 _) (mul_nonneg hnnL n0)
          have c2 := mul_le_mul c1 e2 (Real.rpow_nonneg hg2 _)
            (mul_nonneg (mul_nonneg hnnL n0) n1)
          have c3 := mul_le_mul c2 e01 (Real.rpow_nonneg (mul_nonneg hgm0 hgp0) _)
            (mul_nonneg (mul_nonneg (mul_nonneg hnnL n0) n1) n1)
          have c4 := mul_le_mul c3 e02 (Real.rpow_nonneg (mul_nonneg hgm1 hgp1) _)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hnnL n0) n1) n1) n01)
          exact mul_le_mul c4 e12 (Real.rpow_nonneg (mul_nonneg hgm2 hgp2) _)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hnnL n0) n1) n1)
              n01) n02)
        refine hsh0.trans (h1.trans ?_)
        have hfac : ∀ u α : ℝ, ((M * gCorrUnitB X u) * M) ^ α =
            (M * M) ^ α * (gCorrUnitB X u) ^ α := fun u α => by
          rw [show (M * gCorrUnitB X u) * M = (M * M) * gCorrUnitB X u by ring,
            Real.mul_rpow (by positivity) (gCorrUnitB_pos hX).le]
        rw [hfac |t0 - t1|, hfac |t0 - t2|, hfac |t1 - t2|]
        calc C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
              M ^ (m ^ 2 - m) * M ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4) *
              ((M * M) ^ (m - 1) * (gCorrUnitB X |t0 - t1|) ^ (m - 1)) *
              ((M * M) ^ (m - 1) * (gCorrUnitB X |t0 - t2|) ^ (m - 1)) *
              ((M * M) ^ ((1 : ℝ) / 2) * (gCorrUnitB X |t1 - t2|) ^ ((1 : ℝ) / 2))
            = (C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
                (M ^ (m ^ 2 - m) * M ^ ((3 : ℝ) / 4) * M ^ ((3 : ℝ) / 4) *
                  (M * M) ^ (m - 1) * (M * M) ^ (m - 1) * (M * M) ^ ((1 : ℝ) / 2))) *
              (gCorrUnitB X |t0 - t1|) ^ (m - 1) *
              ((gCorrUnitB X |t0 - t2|) ^ (m - 1) * (gCorrUnitB X |t1 - t2|) ^ ((1 : ℝ) / 2)) := by
              ring
          _ = K0 * (gCorrUnitB X |t0 - t1|) ^ (m - 1) *
              ((gCorrUnitB X |t0 - t2|) ^ (m - 1) * (gCorrUnitB X |t1 - t2|) ^ ((1 : ℝ) / 2)) := by
              rw [hM_comb]
          _ ≤ K0 * (gCorrUnitB X |t0 - t1|) ^ (m - 1) *
              ((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) := by
              exact mul_le_mul_of_nonneg_left hsplit_g
                (mul_nonneg hK0_nn (Real.rpow_nonneg (gCorrUnitB_pos hX).le _))
      have hwprod : 0 ≤ w t0 * w t1 * w t2 :=
        mul_nonneg (mul_nonneg (hw_nn t0 ht0) (hw_nn t1 ht1)) (hw_nn t2 ht2)
      calc (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖)
            * w t0 * w t1 * w t2
          = (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            (w t0 * w t1 * w t2) := by ring
        _ ≤ (K0 * (gCorrUnitB X |t0 - t1|) ^ (m - 1) *
              ((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) +
                (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2))) *
            (w t0 * w t1 * w t2) := mul_le_mul_of_nonneg_right hcore_pt hwprod
        _ = K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) *
            (((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) *
              w t2) := by ring
    have hint_t2_lhs : ∀ t0 t1 : ℝ, MeasureTheory.IntegrableOn
        (fun t2 => (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
          w t0 * w t1 * w t2) (Set.Icc 1 T) := by
      intro t0 t1
      have hrew : (fun t2 =>
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) =
          fun t2 => ∑ d0 ∈ classSupport X,
            ((‖L8 d0 t0‖ ^ (2 * m - 2) * w t0) * (‖L8 d0 t1‖ * w t1)) * (‖L8 d0 t2‖ * w t2) := by
        ext t2; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d0 _ => by ring
      rw [hrew]
      exact MeasureTheory.integrable_finsetSum _ fun d0 hd0 => (hfw_int d0 hd0).const_mul _
    have hstep_t2 : ∀ t0 ∈ Set.Icc (1 : ℝ) T, ∀ t1 ∈ Set.Icc (1 : ℝ) T,
        (∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) ≤
        (K0 * B2) * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) := by
      intro t0 ht0 t1 ht1
      have hint_a : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) * w t2) (Set.Icc 1 T) := by
        have : (fun t2 => (gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) * w t2) =
            fun t2 => (gCorrUnitB X |t2 - t0|) ^ (m - 1 / 2) / (1 + t2) := by
          ext t2; rw [abs_sub_comm]; dsimp only [w]; ring
        rw [this]; exact integrableOn_gCorrUnitB_rpow_div hX (by linarith)
      have hint_b : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2) * w t2) (Set.Icc 1 T) := by
        have : (fun t2 => (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2) * w t2) =
            fun t2 => (gCorrUnitB X |t2 - t1|) ^ (m - 1 / 2) / (1 + t2) := by
          ext t2; rw [abs_sub_comm]; dsimp only [w]; ring
        rw [this]; exact integrableOn_gCorrUnitB_rpow_div hX (by linarith)
      have hint_rhs : MeasureTheory.IntegrableOn
          (fun t2 => K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) *
            (((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) * w t2))
          (Set.Icc 1 T) := by
        have hrew : (fun t2 => K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) *
              (((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) +
                (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) * w t2)) =
            fun t2 => (K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1)) *
              ((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) * w t2 +
                (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2) * w t2) := by ext t2; ring
        rw [hrew]; exact (hint_a.add hint_b).const_mul _
      have hmono := MeasureTheory.setIntegral_mono_on (hint_t2_lhs t0 t1) hint_rhs measurableSet_Icc
        (hpt_triple t0 ht0 t1 ht1)
      rw [MeasureTheory.integral_const_mul] at hmono
      have hsum_int :
          (∫ t2 in Set.Icc (1 : ℝ) T,
            ((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) * w t2)
          ≤ B2 := by
        have hrew : (fun t2 => ((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) +
              (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) * w t2) =
            fun t2 => (gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) * w t2 +
              (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2) * w t2 := by ext t2; ring
        rw [hrew, MeasureTheory.integral_add hint_a hint_b]
        have ha : (∫ t2 in Set.Icc (1 : ℝ) T, (gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) * w t2) ≤
            (2 + 2 * C2) * M * L ^ (max 1 (m - 3 / 2)) := by
          simpa [abs_sub_comm] using hint_g2_bound t0
        have hb : (∫ t2 in Set.Icc (1 : ℝ) T, (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2) * w t2) ≤
            (2 + 2 * C2) * M * L ^ (max 1 (m - 3 / 2)) := by
          simpa [abs_sub_comm] using hint_g2_bound t1
        dsimp only [B2]; linarith
      refine hmono.trans ?_
      have hcoef_nn : 0 ≤ K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) :=
        mul_nonneg (mul_nonneg hK0_nn (hw_nn t0 ht0))
          (mul_nonneg (Real.rpow_nonneg (gCorrUnitB_pos hX).le _) (hw_nn t1 ht1))
      calc K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) *
            ∫ t2 in Set.Icc (1 : ℝ) T,
              ((gCorrUnitB X |t0 - t2|) ^ (m - 1 / 2) + (gCorrUnitB X |t1 - t2|) ^ (m - 1 / 2)) * w t2
          ≤ K0 * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) * B2 :=
            mul_le_mul_of_nonneg_left hsum_int hcoef_nn
        _ = (K0 * B2) * w t0 * ((gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) := by ring
    have hint_t1_lhs : ∀ t0 : ℝ, MeasureTheory.IntegrableOn
        (fun t1 => ∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) (Set.Icc 1 T) := by
      intro t0
      have hrew : (fun t1 => ∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) =
          fun t1 => ∑ d0 ∈ classSupport X,
            ((‖L8 d0 t0‖ ^ (2 * m - 2) * w t0) * (∫ t2 in Set.Icc (1 : ℝ) T, ‖L8 d0 t2‖ * w t2)) *
              (‖L8 d0 t1‖ * w t1) := by
        ext t1
        have hsum_rew : (fun t2 =>
            (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
              w t0 * w t1 * w t2) =
            fun t2 => ∑ d0 ∈ classSupport X,
              ((‖L8 d0 t0‖ ^ (2 * m - 2) * w t0) * (‖L8 d0 t1‖ * w t1)) * (‖L8 d0 t2‖ * w t2) := by
          ext t2; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d0 _ => by ring
        rw [hsum_rew, MeasureTheory.integral_finsetSum _ fun d0 hd0 => (hfw_int d0 hd0).const_mul _]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        rw [MeasureTheory.integral_const_mul]; ring
      rw [hrew]
      exact MeasureTheory.integrable_finsetSum _ fun d0 hd0 => (hfw_int d0 hd0).const_mul _
    have hstep_t1 : ∀ t0 ∈ Set.Icc (1 : ℝ) T,
        (∫ t1 in Set.Icc (1 : ℝ) T, ∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) ≤
        (K0 * B2 * B1) * w t0 := by
      intro t0 ht0
      have hint_g1 : MeasureTheory.IntegrableOn
          (fun t1 => (gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) (Set.Icc 1 T) := by
        have : (fun t1 => (gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) =
            fun t1 => (gCorrUnitB X |t1 - t0|) ^ (m - 1) / (1 + t1) := by
          ext t1; rw [abs_sub_comm]; dsimp only [w]; ring
        rw [this]; exact integrableOn_gCorrUnitB_rpow_div hX (by linarith)
      have hmono := MeasureTheory.setIntegral_mono_on (hint_t1_lhs t0)
        (hint_g1.const_mul ((K0 * B2) * w t0)) measurableSet_Icc (hstep_t2 t0 ht0)
      rw [MeasureTheory.integral_const_mul] at hmono
      refine hmono.trans ?_
      have h1 : (∫ t1 in Set.Icc (1 : ℝ) T, (gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1) ≤ B1 := by
        simpa [abs_sub_comm] using hint_g1_bound t0
      calc (K0 * B2) * w t0 * ∫ t1 in Set.Icc (1 : ℝ) T, (gCorrUnitB X |t0 - t1|) ^ (m - 1) * w t1
          ≤ (K0 * B2) * w t0 * B1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hK0_nn hB2_nn) (hw_nn t0 ht0))
        _ = (K0 * B2 * B1) * w t0 := by ring
    have hint_t0_lhs : MeasureTheory.IntegrableOn
        (fun t0 => ∫ t1 in Set.Icc (1 : ℝ) T, ∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) (Set.Icc 1 T) := by
      have hrew : (fun t0 => ∫ t1 in Set.Icc (1 : ℝ) T, ∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) =
          fun t0 => ∑ d0 ∈ classSupport X,
            ((∫ t1 in Set.Icc (1 : ℝ) T, ‖L8 d0 t1‖ * w t1) *
             (∫ t2 in Set.Icc (1 : ℝ) T, ‖L8 d0 t2‖ * w t2)) *
              (‖L8 d0 t0‖ ^ (2 * m - 2) * w t0) := by
        ext t0
        have h1_rew : (fun t1 => ∫ t2 in Set.Icc (1 : ℝ) T,
            (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
              w t0 * w t1 * w t2) =
            fun t1 => ∑ d0 ∈ classSupport X,
              ((‖L8 d0 t0‖ ^ (2 * m - 2) * w t0) *
               (∫ t2 in Set.Icc (1 : ℝ) T, ‖L8 d0 t2‖ * w t2)) * (‖L8 d0 t1‖ * w t1) := by
          ext t1
          have h2_rew : (fun t2 =>
              (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
                w t0 * w t1 * w t2) =
              fun t2 => ∑ d0 ∈ classSupport X,
                ((‖L8 d0 t0‖ ^ (2 * m - 2) * w t0) * (‖L8 d0 t1‖ * w t1)) * (‖L8 d0 t2‖ * w t2) := by
            ext t2; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d0 _ => by ring
          rw [h2_rew, MeasureTheory.integral_finsetSum _ fun d0 hd0 => (hfw_int d0 hd0).const_mul _]
          refine Finset.sum_congr rfl fun d0 _ => ?_
          rw [MeasureTheory.integral_const_mul]; ring
        rw [h1_rew, MeasureTheory.integral_finsetSum _ fun d0 hd0 => (hfw_int d0 hd0).const_mul _]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        rw [MeasureTheory.integral_const_mul]; ring
      rw [hrew]
      exact MeasureTheory.integrable_finsetSum _ fun d0 hd0 => (hfpw_int d0 hd0).const_mul _
    have hstep_t0 :
        (∫ t0 in Set.Icc (1 : ℝ) T, ∫ t1 in Set.Icc (1 : ℝ) T, ∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2) ≤
        K0 * B2 * B1 * (2 * L) := by
      have hmono := MeasureTheory.setIntegral_mono_on hint_t0_lhs
        (hw_int.const_mul (K0 * B2 * B1)) measurableSet_Icc hstep_t1
      rw [MeasureTheory.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hW_le (by positivity))
    have htriple_nn : 0 ≤
        ∫ t0 in Set.Icc (1 : ℝ) T, ∫ t1 in Set.Icc (1 : ℝ) T, ∫ t2 in Set.Icc (1 : ℝ) T,
          (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
            w t0 * w t1 * w t2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t0 ht0 =>
        MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t1 ht1 =>
          MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t2 ht2 =>
            mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
                (norm_nonneg _)) (hw_nn t0 ht0)) (hw_nn t1 ht1)) (hw_nn t2 ht2)
    have hW_pow : (∫ t in Set.Icc (1 : ℝ) T, w t) ^ (2 * m - 3) ≤ 2 ^ (2 * m - 3) * L ^ (2 * m - 3) := by
      calc (∫ t in Set.Icc (1 : ℝ) T, w t) ^ (2 * m - 3)
          ≤ (2 * L) ^ (2 * m - 3) := Real.rpow_le_rpow hW_pos.le hW_le (by linarith)
        _ = 2 ^ (2 * m - 3) * L ^ (2 * m - 3) := Real.mul_rpow (by norm_num) hLpos.le
    have hfinal_comb :
        4 ^ (2 * m) * ((2 ^ (2 * m - 3) * L ^ (2 * m - 3)) * (K0 * B2 * B1 * (2 * L))) ≤
        4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * CM *
          X * L ^ (2 * m ^ 2 - m + 1) := by
      have hM_all : M ^ (m ^ 2 + 3 * m - 3 / 2) * M * M = M ^ (m ^ 2 + 3 * m + 1 / 2) := by
        rw [show m ^ 2 + 3 * m + 1 / 2 = (m ^ 2 + 3 * m - 3 / 2) + 1 + 1 by ring,
          Real.rpow_add hMpos, Real.rpow_add hMpos, Real.rpow_one]
      have hL_all :
          L ^ (2 * m - 3) * L ^ ((m - 1) ^ 2 + 1 / 2) * L * L ^ (max 1 (m - 2)) *
            L ^ (max 1 (m - 3 / 2)) * L ^ ((1 : ℝ) / 2) =
          L ^ ((2 * m - 3) + ((m - 1) ^ 2 + 1 / 2) + 1 + max 1 (m - 2) + max 1 (m - 3 / 2) + 1 / 2) := by
        conv_lhs =>
          rw [show L ^ (2 * m - 3) * L ^ ((m - 1) ^ 2 + 1 / 2) * L =
              L ^ (2 * m - 3) * L ^ ((m - 1) ^ 2 + 1 / 2) * L ^ (1 : ℝ) by rw [Real.rpow_one]]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
          ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      have hM_le := hMbound L hL1.le
      have hL_le : L ^ ((2 * m - 3) + ((m - 1) ^ 2 + 1 / 2) + 1 + max 1 (m - 2) +
          max 1 (m - 3 / 2) + 1 / 2) ≤ L ^ (2 * m ^ 2 - m + 1) :=
        Real.rpow_le_rpow_of_exponent_le hL1.le (tail_exponent_margin hm)
      calc 4 ^ (2 * m) * ((2 ^ (2 * m - 3) * L ^ (2 * m - 3)) * (K0 * B2 * B1 * (2 * L)))
          = 4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * X *
              (L ^ (2 * m - 3) * L ^ ((m - 1) ^ 2 + 1 / 2) * L * L ^ (max 1 (m - 2)) *
                L ^ (max 1 (m - 3 / 2))) *
              (M ^ (m ^ 2 + 3 * m - 3 / 2) * M * M) := by dsimp only [K0, B2, B1]; ring
        _ = 4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * X *
              (L ^ (2 * m - 3) * L ^ ((m - 1) ^ 2 + 1 / 2) * L * L ^ (max 1 (m - 2)) *
                L ^ (max 1 (m - 3 / 2))) *
              M ^ (m ^ 2 + 3 * m + 1 / 2) := by rw [hM_all]
        _ ≤ 4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * X *
              (L ^ (2 * m - 3) * L ^ ((m - 1) ^ 2 + 1 / 2) * L * L ^ (max 1 (m - 2)) *
                L ^ (max 1 (m - 3 / 2))) *
              (CM * L ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = 4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * CM * X *
              (L ^ (2 * m - 3) * L ^ ((m - 1) ^ 2 + 1 / 2) * L * L ^ (max 1 (m - 2)) *
                L ^ (max 1 (m - 3 / 2)) * L ^ ((1 : ℝ) / 2)) := by ring
        _ = 4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * CM * X *
              L ^ ((2 * m - 3) + ((m - 1) ^ 2 + 1 / 2) + 1 + max 1 (m - 2) +
                max 1 (m - 3 / 2) + 1 / 2) := by rw [hL_all]
        _ ≤ 4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * CM * X *
              L ^ (2 * m ^ 2 - m + 1) :=
            mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m))
        ≤ 4 ^ (2 * m) * ∑ d0 ∈ classSupport X, (∫ t in Set.Icc (1 : ℝ) T, ‖L8 d0 t‖ * w t) ^ (2 * m) :=
          hlift_sum
      _ ≤ 4 ^ (2 * m) * ((∫ t in Set.Icc (1 : ℝ) T, w t) ^ (2 * m - 3) *
            ∫ t0 in Set.Icc (1 : ℝ) T, ∫ t1 in Set.Icc (1 : ℝ) T, ∫ t2 in Set.Icc (1 : ℝ) T,
              (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) *
                w t0 * w t1 * w t2) :=
          mul_le_mul_of_nonneg_left hred (by positivity)
      _ ≤ 4 ^ (2 * m) * ((2 ^ (2 * m - 3) * L ^ (2 * m - 3)) * (K0 * B2 * B1 * (2 * L))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hW_pow hstep_t0 htriple_nn (by positivity))
            (by positivity)
      _ ≤ 4 ^ (2 * m) * 2 ^ (2 * m - 3) * C0 * (4 + 4 * C2) * (2 + 2 * C1) * 2 * CM *
            X * L ^ (2 * m ^ 2 - m + 1) := hfinal_comb

/-!
## Brique 4 : Assemblage final `lem42_engine` (cas `k = 2`) depuis `UnitIntervalMomentBound` + `ShiftedMoments3TailBound`
-/

/-- Borne sur `[0, 1]` (prouvée sans `sorry` dans `GzUnitIntervalBridge.unit_interval_moment_k2_of_harper`). -/
def UnitIntervalMomentBound (classSupport : ℝ → Finset ℕ) (classLHalf : ℕ → ℝ → ℂ) (m : ℝ) : Prop :=
  ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
    (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖) ^ (2 * m)) ≤
      C * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)

private lemma add_rpow_le_two_rpow_mul_aux {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow (by norm_num) hb
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha p))
            (Real.rpow_nonneg (by norm_num) p)
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow (by norm_num) ha
      _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb p))
            (Real.rpow_nonneg (by norm_num) p)

/-- Théorème d'assemblage final pour `GZLem42.lem42_engine` (cas `k = 2`, tout `0 < T ≤ X`, `3 ≤ X`) :
combine `UnitIntervalMomentBound` et `tail_moment_k2_of_shifted3` pour tout `expTarget ≥ 2m² - m + 1`. -/
theorem lem42_engine_k2_of_unit_and_harper
    {classSupport : ℝ → Finset ℕ} {classLHalf L8 : ℕ → ℝ → ℂ} {m expTarget : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m)
    (hexp : 2 * m ^ 2 - m + 1 ≤ expTarget)
    (hunit : UnitIntervalMomentBound classSupport classLHalf m)
    (hshift : ShiftedMoments3TailBound classSupport L8 m)
    (hlift : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ t : ℝ, ‖classLHalf d0 t‖ ≤ 4 * ‖L8 d0 t‖)
    (hcont_cl : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, Continuous (fun t => ‖classLHalf d0 t‖))
    (hcont_L8 : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, Continuous (fun t => ‖L8 d0 t‖)) :
    ∃ C > 0, ∀ (X T : ℝ), 3 ≤ X → 0 < T → T ≤ X →
      (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) ≤
        C * X * (Real.log X) ^ expTarget := by
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  obtain ⟨Cu, hCu, hU⟩ := hunit
  obtain ⟨Ct, hCt, hT⟩ := tail_moment_k2_of_shifted3 hm hshift hlift hcont_L8
  refine ⟨2 ^ (2 * m) * (Cu + Ct), by positivity, fun X T hX hT0 hTX => ?_⟩
  have hXpos : 0 < X := by linarith
  have hL1 : 1 < Real.log X := log_gt_one_of_three_le hX
  have hLpos : 0 < Real.log X := lt_trans zero_lt_one hL1
  have hLexp_le : (Real.log X) ^ (2 * m ^ 2 - m + 1) ≤ (Real.log X) ^ expTarget :=
    Real.rpow_le_rpow_of_exponent_le hL1.le hexp
  have hunit_div : ∀ (b : ℝ), 0 ≤ b → b ≤ 1 →
      (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) b, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) ≤
      Cu * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
    intro b hb0 hb1
    refine le_trans ?_ (hU X hX)
    refine Finset.sum_le_sum fun d0 hd0 => ?_
    have hint_b : MeasureTheory.IntegrableOn (fun t => ‖classLHalf d0 t‖ / (1 + t)) (Set.Icc 0 b) :=
      ((hcont_cl X hX d0 hd0).continuousOn.div (continuousOn_const.add continuousOn_id)
        fun t ht => by
          show (1 : ℝ) + t ≠ 0
          have ht0 : (0 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
          linarith).integrableOn_Icc
    have hint_1 : MeasureTheory.IntegrableOn (fun t => ‖classLHalf d0 t‖) (Set.Icc 0 1) :=
      (hcont_cl X hX d0 hd0).continuousOn.integrableOn_Icc
    have hle1 : (∫ t in Set.Icc (0 : ℝ) b, ‖classLHalf d0 t‖ / (1 + t)) ≤
        ∫ t in Set.Icc (0 : ℝ) b, ‖classLHalf d0 t‖ :=
      MeasureTheory.setIntegral_mono_on hint_b (hint_1.mono_set (Set.Icc_subset_Icc_right hb1))
        measurableSet_Icc fun t ht => div_le_self (norm_nonneg _) (by linarith [ht.1])
    have hle2 : (∫ t in Set.Icc (0 : ℝ) b, ‖classLHalf d0 t‖) ≤
        ∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖ :=
      MeasureTheory.setIntegral_mono_set hint_1 (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right hb1))
    exact Real.rpow_le_rpow
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t ht =>
        div_nonneg (norm_nonneg _) (by linarith [ht.1]))
      (hle1.trans hle2) (by linarith)
  by_cases hT1 : T ≤ 1
  · have h1 := hunit_div T hT0.le hT1
    have h2 : Cu * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) ≤
        2 ^ (2 * m) * (Cu + Ct) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
      have h2m_ge1 : (1 : ℝ) ≤ 2 ^ (2 * m) := Real.one_le_rpow (by norm_num) (by linarith)
      have hC_le : Cu ≤ 2 ^ (2 * m) * (Cu + Ct) := by nlinarith
      have hnn : 0 ≤ X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by positivity
      calc Cu * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)
          = Cu * (X * (Real.log X) ^ (2 * m ^ 2 - m + 1)) := by ring
        _ ≤ (2 ^ (2 * m) * (Cu + Ct)) * (X * (Real.log X) ^ (2 * m ^ 2 - m + 1)) :=
            mul_le_mul_of_nonneg_right hC_le hnn
        _ = 2 ^ (2 * m) * (Cu + Ct) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by ring
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hLexp_le (by positivity))
  · replace hT1 : 1 < T := lt_of_not_ge hT1
    have hsplit : ∀ d0 ∈ classSupport X,
        (∫ t in Set.Icc (0 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m) ≤
        2 ^ (2 * m) * ((∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m) +
          (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) := by
      intro d0 hd0
      have hint01 : IntervalIntegrable (fun t => ‖classLHalf d0 t‖ / (1 + t))
          MeasureTheory.volume 0 1 :=
        ((hcont_cl X hX d0 hd0).continuousOn.div (continuousOn_const.add continuousOn_id)
          (s := Set.uIcc (0 : ℝ) 1) fun t ht => by
            show (1 : ℝ) + t ≠ 0
            have ht0 : (0 : ℝ) ≤ t := by
              rcases Set.mem_uIcc.mp ht with h | h <;> linarith
            linarith).intervalIntegrable
      have hint1T : IntervalIntegrable (fun t => ‖classLHalf d0 t‖ / (1 + t))
          MeasureTheory.volume 1 T :=
        ((hcont_cl X hX d0 hd0).continuousOn.div (continuousOn_const.add continuousOn_id)
          (s := Set.uIcc (1 : ℝ) T) fun t ht => by
            show (1 : ℝ) + t ≠ 0
            have ht0 : (0 : ℝ) ≤ t := by
              rcases Set.mem_uIcc.mp ht with h | h <;> linarith
            linarith).intervalIntegrable
      have hadd : (∫ t in Set.Icc (0 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) =
          (∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖ / (1 + t)) +
          (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hT0.le, ← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_of_le hT1.le]
        exact (intervalIntegral.integral_add_adjacent_intervals hint01 hint1T).symm
      rw [hadd]
      exact add_rpow_le_two_rpow_mul_aux
        (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t ht =>
          div_nonneg (norm_nonneg _) (by linarith [ht.1]))
        (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t ht =>
          div_nonneg (norm_nonneg _) (by linarith [ht.1]))
        (by linarith)
    have hsum_le :
        (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) ≤
        2 ^ (2 * m) * (Cu + Ct) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
      calc (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m))
          ≤ ∑ d0 ∈ classSupport X,
              2 ^ (2 * m) * ((∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m) +
                (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) :=
            Finset.sum_le_sum hsplit
        _ = 2 ^ (2 * m) *
              ((∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m)) +
               (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (1 : ℝ) T, ‖classLHalf d0 t‖ / (1 + t)) ^ (2 * m))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 2 ^ (2 * m) *
              (Cu * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) +
               Ct * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hunit_div 1 zero_le_one le_rfl) (hT X T hX hT1.le hTX))
              (by positivity)
        _ = 2 ^ (2 * m) * (Cu + Ct) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by ring
    exact hsum_le.trans (mul_le_mul_of_nonneg_left hLexp_le (by positivity))


/-!
## 1. Noyaux `gCorrUnitU` / `gCorrGZU` (valables dès `3 ≤ X`) et collapse d'exposants sur coquille `Δ`
-/

/-- Noyau unité sur `[0, 1]`. -/
noncomputable def gCorrUnitU (X u : ℝ) : ℝ :=
  if u ≤ 1 / Real.log X then Real.log X
  else if u ≤ 1 then 1 / u
  else 1

/-- Noyau complet `gCorrGZ`. -/
noncomputable def gCorrGZU (X u : ℝ) : ℝ :=
  if u ≤ 1 / Real.log X then Real.log X
  else if u ≤ 10 then 1 / u
  else max 1 (Real.log (Real.log u))

private lemma log_gt_one_U {X : ℝ} (hX : 3 ≤ X) : 1 < Real.log X := by
  have : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_three hX
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this

private lemma gCorrUnitU_eq_log {X u : ℝ} (hu : u ≤ 1 / Real.log X) :
    gCorrUnitU X u = Real.log X := by
  simp only [gCorrUnitU, hu, ↓reduceIte]

private lemma gCorrUnitU_eq_one_div {X u : ℝ} (h1 : 1 / Real.log X < u) (h2 : u ≤ 1) :
    gCorrUnitU X u = 1 / u := by
  have h1' : ¬ u ≤ 1 / Real.log X := not_le.mpr h1
  simp only [gCorrUnitU, h1', h2, ↓reduceIte]

private lemma gCorrUnitU_pos {X u : ℝ} (hX : 3 ≤ X) : 0 < gCorrUnitU X u := by
  have hL : 0 < Real.log X := lt_trans zero_lt_one (log_gt_one_U hX)
  unfold gCorrUnitU; split_ifs with h1 h2
  · exact hL
  · exact div_pos one_pos (lt_of_lt_of_le (div_pos one_pos hL) (le_of_not_ge h1))
  · exact zero_lt_one

private lemma gCorrUnitU_le_log {X u : ℝ} (hX : 3 ≤ X) : gCorrUnitU X u ≤ Real.log X := by
  have hL1 : 1 < Real.log X := log_gt_one_U hX
  have hLpos : 0 < Real.log X := by linarith
  unfold gCorrUnitU; split_ifs with h1 h2
  · exact le_rfl
  · have hu : 1 / Real.log X < u := lt_of_not_ge h1
    rw [div_le_iff₀ (lt_trans (div_pos one_pos hLpos) hu)]
    have := (div_lt_iff₀ hLpos).mp hu
    linarith
  · exact hL1.le

private lemma gCorrGZU_pos {X u : ℝ} (hX : 3 ≤ X) : 0 < gCorrGZU X u := by
  have hL : 0 < Real.log X := lt_trans zero_lt_one (log_gt_one_U hX)
  unfold gCorrGZU; split_ifs with h1 h2
  · exact hL
  · exact div_pos one_pos (lt_of_lt_of_le (div_pos one_pos hL) (le_of_not_ge h1))
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma gCorrGZU_eq_gCorrUnitU_of_le_one {X u : ℝ} (hu : u ≤ 1) :
    gCorrGZU X u = gCorrUnitU X u := by
  unfold gCorrGZU gCorrUnitU
  by_cases h1 : u ≤ 1 / Real.log X
  · simp only [h1, ↓reduceIte]
  · have h10 : u ≤ 10 := by linarith
    simp only [h1, hu, h10, ↓reduceIte]

private lemma gCorrGZU_le_inv_delta {X Δ u : ℝ} (hX : 3 ≤ X)
    (hΔL : 1 / (2 * Real.log X) ≤ Δ) (hu1 : 2 * Δ ≤ u) (hu2 : u ≤ 10) :
    gCorrGZU X u ≤ Δ⁻¹ := by
  have hLpos : 0 < Real.log X := lt_trans zero_lt_one (log_gt_one_U hX)
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔL
  have hinv_le : 1 / Real.log X ≤ 2 * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hΔL (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (1 / (2 * Real.log X)) = 1 / Real.log X := by field_simp [hLpos.ne']
    linarith
  unfold gCorrGZU
  split_ifs with h1
  · rw [← one_div, le_div_iff₀ hΔpos]
    have hle : 2 * Δ ≤ 1 / Real.log X := le_trans hu1 h1
    rw [le_div_iff₀ hLpos] at hle
    linarith
  · rw [one_div]
    exact inv_anti₀ hΔpos (by linarith)

private lemma measurable_gCorrUnitU (X : ℝ) : Measurable (gCorrUnitU X) := by
  unfold gCorrUnitU
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.div measurable_id) measurable_const

private lemma measurable_abs_t_sub (a : ℝ) : Measurable (fun t : ℝ => |t - a|) := by
  measurability

private lemma measurable_abs_sub_t (a : ℝ) : Measurable (fun t : ℝ => |a - t|) := by
  measurability

private lemma measurable_abs_fst_sub_snd : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|) := by
  measurability

private lemma measurable_abs_const_sub_snd (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => |a - p.2|) := by
  measurability

private lemma integrableOn_gCorrUnitU_rpow {X a α c d : ℝ} (hX : 3 ≤ X) (hα : 0 ≤ α) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (gCorrUnitU X |t - a|) ^ α) (Set.Icc c d) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc c d)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hmeas : Measurable (fun t : ℝ => (gCorrUnitU X |t - a|) ^ α) :=
    ((measurable_gCorrUnitU X).comp (measurable_abs_t_sub a)).pow_const α
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable ((Real.log X) ^ α) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (gCorrUnitU_pos hX).le α)]
  exact Real.rpow_le_rpow (gCorrUnitU_pos hX).le (gCorrUnitU_le_log hX) hα

/-- Variante avec `|a - t|` au lieu de `|t - a|` (évite `simpa` + `abs_sub_comm`
sur des `IntegrableOn`, dont la tête `Integrable` diverge syntaxiquement). -/
private lemma integrableOn_gCorrUnitU_rpow' {X a α c d : ℝ} (hX : 3 ≤ X) (hα : 0 ≤ α) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (gCorrUnitU X |a - t|) ^ α) (Set.Icc c d) :=
  (integrableOn_gCorrUnitU_rpow (X := X) (a := a) (α := α) (c := c) (d := d) hX hα).congr_fun
    (fun t _ => by rw [abs_sub_comm]) measurableSet_Icc

private lemma integral_gCorrUnitU_rpow_delta_le {X Δ α : ℝ} (hX : 3 ≤ X)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hα : 0 ≤ α) :
    let L := Real.log X
    (∫ v in (0 : ℝ)..Δ, (gCorrUnitU X v) ^ α) ≤
      if α < 1 then (1 / (1 - α)) * Δ ^ (1 - α)
      else if α = 1 then 1 + Real.log L
      else (α / (α - 1)) * L ^ (α - 1) := by
  intro L
  have hL_gt1 : 1 < L := log_gt_one_U hX
  have hLpos : 0 < L := by linarith
  by_cases hΔL : Δ ≤ 1 / L
  · have heq : (∫ v in (0 : ℝ)..Δ, (gCorrUnitU X v) ^ α) = Δ * L ^ α := by
      have hc : (∫ v in (0 : ℝ)..Δ, (gCorrUnitU X v) ^ α) = ∫ _v in (0 : ℝ)..Δ, L ^ α :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hΔ0.le] at hv
          exact congrArg (· ^ α) (gCorrUnitU_eq_log (hv.2.trans hΔL))
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [heq]
    have hΔL1 : Δ * L ≤ 1 := (le_div_iff₀ hLpos).mp hΔL
    split_ifs with hlt heq1
    · have h1a : 0 < 1 - α := sub_pos.mpr hlt
      have hpow : (Δ * L) ^ α ≤ 1 := Real.rpow_le_one (by positivity) hΔL1 hα
      have hsplit : Δ * L ^ α = Δ ^ (1 - α) * (Δ * L) ^ α := by
        rw [Real.mul_rpow hΔ0.le hLpos.le, ← mul_assoc, ← Real.rpow_add hΔ0]; simp
      rw [hsplit]
      have hge1 : 1 ≤ 1 / (1 - α) := (one_le_div h1a).mpr (by linarith)
      calc Δ ^ (1 - α) * (Δ * L) ^ α ≤ Δ ^ (1 - α) * 1 :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hΔ0.le _)
        _ ≤ (1 / (1 - α)) * Δ ^ (1 - α) := by nlinarith [Real.rpow_nonneg hΔ0.le (1 - α)]
    · subst heq1; rw [Real.rpow_one]; linarith [Real.log_pos hL_gt1]
    · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq1)
      have hle : Δ * L ^ α ≤ L ^ (α - 1) := by
        calc Δ * L ^ α ≤ (1 / L) * L ^ α := mul_le_mul_of_nonneg_right hΔL (Real.rpow_nonneg hLpos.le _)
          _ = L ^ (α - 1) := by rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hLpos]; congr 1; ring
      have hge1 : 1 ≤ α / (α - 1) := (one_le_div (sub_pos.mpr hgt)).mpr (by linarith)
      nlinarith [Real.rpow_nonneg hLpos.le (α - 1)]
  · replace hΔL : 1 / L < Δ := lt_of_not_ge hΔL
    have hsplit : (∫ v in (0 : ℝ)..Δ, (gCorrUnitU X v) ^ α) = L ^ (α - 1) + ∫ v in (1 / L)..Δ, v ^ (-α) := by
      have h1 : (∫ v in (0 : ℝ)..(1 / L), (gCorrUnitU X v) ^ α) = L ^ (α - 1) := by
        have hc : (∫ v in (0 : ℝ)..(1 / L), (gCorrUnitU X v) ^ α) = ∫ _v in (0 : ℝ)..(1 / L), L ^ α :=
          intervalIntegral.integral_congr fun v hv => by
            rw [Set.uIcc_of_le (by positivity)] at hv
            exact congrArg (· ^ α) (gCorrUnitU_eq_log hv.2)
        rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_div,
          ← Real.rpow_neg_one, ← Real.rpow_add hLpos]; congr 1; ring
      have h2 : (∫ v in (1 / L)..Δ, (gCorrUnitU X v) ^ α) = ∫ v in (1 / L)..Δ, v ^ (-α) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => by
          rw [Set.uIoc_of_le hΔL.le] at hv
          have hvpos : 0 < v := lt_trans (div_pos one_pos hLpos) hv.1
          rw [gCorrUnitU_eq_one_div hv.1 (hv.2.trans hΔ1), one_div, Real.inv_rpow hvpos.le,
            Real.rpow_neg hvpos.le])
      rw [← h1, ← h2]
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact (intervalIntegrable_const (c := L ^ α)).congr fun v hv => by
          rw [Set.uIoc_of_le (by positivity)] at hv
          exact (congrArg (· ^ α) (gCorrUnitU_eq_log hv.2)).symm
      · refine (ContinuousOn.intervalIntegrable (fun v hv => by
          rw [Set.uIcc_of_le hΔL.le] at hv
          exact (Real.continuousAt_rpow_const v (-α)
            (Or.inl (ne_of_gt (lt_of_lt_of_le (div_pos one_pos hLpos) hv.1)))).continuousWithinAt)).congr fun v hv => by
          rw [Set.uIoc_of_le hΔL.le] at hv
          have hvpos : 0 < v := lt_trans (div_pos one_pos hLpos) hv.1
          rw [gCorrUnitU_eq_one_div hv.1 (hv.2.trans hΔ1), one_div, Real.inv_rpow hvpos.le,
            Real.rpow_neg hvpos.le]
    rw [hsplit]
    have h0not : (0 : ℝ) ∉ Set.uIcc (1 / L) Δ := by
      rw [Set.uIcc_of_le hΔL.le]; simp only [Set.mem_Icc, not_and_or, not_le]
      exact Or.inl (div_pos one_pos hLpos)
    split_ifs with hlt heq1
    · rw [integral_rpow (Or.inl (by linarith))]
      have hpow : (1 / L) ^ (-α + 1) = L ^ (α - 1) := by
        rw [one_div, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le]; congr 1; ring
      rw [hpow, show -α + 1 = 1 - α by ring]
      have h1a : 0 < 1 - α := sub_pos.mpr hlt
      have hLnn : 0 ≤ L ^ (α - 1) := Real.rpow_nonneg hLpos.le _
      rw [one_div_mul_eq_div, ← le_sub_iff_add_le]
      have hsub : Δ ^ (1 - α) / (1 - α) - (Δ ^ (1 - α) - L ^ (α - 1)) / (1 - α) =
          L ^ (α - 1) / (1 - α) := by ring
      rw [hsub, le_div_iff₀ h1a]
      nlinarith
    · subst heq1
      rw [sub_self, Real.rpow_zero]
      have hconv : (∫ v in (1 / L)..Δ, v ^ (-(1 : ℝ))) = ∫ v in (1 / L)..Δ, v⁻¹ :=
        intervalIntegral.integral_congr fun v _ => Real.rpow_neg_one v
      rw [hconv, integral_inv h0not, div_eq_mul_inv, inv_div, div_one]
      linarith [Real.log_le_log (by positivity) (mul_le_of_le_one_left hLpos.le hΔ1)]
    · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq1)
      rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
      have hpow : (1 / L) ^ (-α + 1) = L ^ (α - 1) := by
        rw [one_div, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le]; congr 1; ring
      rw [hpow, show -α + 1 = 1 - α by ring]
      have hden : 0 < α - 1 := sub_pos.mpr hgt
      have hrew : (Δ ^ (1 - α) - L ^ (α - 1)) / (1 - α) = (L ^ (α - 1) - Δ ^ (1 - α)) / (α - 1) := by
        rw [div_eq_div_iff (by linarith) hden.ne']; ring
      rw [hrew]
      have hstep : L ^ (α - 1) + (L ^ (α - 1) - Δ ^ (1 - α)) / (α - 1) ≤
          L ^ (α - 1) + L ^ (α - 1) / (α - 1) := by
        have h1 : L ^ (α - 1) - Δ ^ (1 - α) ≤ L ^ (α - 1) :=
          sub_le_self _ (Real.rpow_nonneg hΔ0.le (1 - α))
        have h2 : (L ^ (α - 1) - Δ ^ (1 - α)) / (α - 1) ≤ L ^ (α - 1) / (α - 1) :=
          div_le_div_of_nonneg_right h1 hden.le
        linarith
      refine hstep.trans_eq ?_; field_simp [hden.ne']; ring

private lemma integral_gCorrUnitU_rpow_delta_unified {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ (X Δ : ℝ), 3 ≤ X → 0 < Δ → Δ ≤ 1 →
      let L := Real.log X
      (∫ v in (0 : ℝ)..Δ, (gCorrUnitU X v) ^ α) ≤
        C * (1 + Real.log L) * Δ ^ (1 - min α 1) * L ^ (max (α - 1) 0) := by
  have h1_le_1log : ∀ X : ℝ, 3 ≤ X → 1 ≤ 1 + Real.log (Real.log X) := fun X hX =>
    by linarith [Real.log_pos (log_gt_one_U hX)]
  by_cases hlt : α < 1
  · refine ⟨1 / (1 - α), by positivity, fun X Δ hX hΔ0 hΔ1 => ?_⟩
    have h := integral_gCorrUnitU_rpow_delta_le hX hΔ0 hΔ1 hα
    dsimp only at h ⊢
    simp only [hlt, ↓reduceIte] at h
    rw [min_eq_left hlt.le, max_eq_right (by linarith), Real.rpow_zero, mul_one]
    have h1 := h1_le_1log X hX
    have hnn : 0 ≤ (1 / (1 - α)) * Δ ^ (1 - α) := by positivity
    calc (∫ v in (0 : ℝ)..Δ, (gCorrUnitU X v) ^ α) ≤ (1 / (1 - α)) * Δ ^ (1 - α) := h
      _ ≤ (1 / (1 - α)) * (1 + Real.log (Real.log X)) * Δ ^ (1 - α) := by nlinarith
  · by_cases heq : α = 1
    · subst heq
      refine ⟨1, by norm_num, fun X Δ hX hΔ0 hΔ1 => ?_⟩
      have h := integral_gCorrUnitU_rpow_delta_le hX hΔ0 hΔ1 hα
      dsimp only at h ⊢
      simpa using h
    · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      refine ⟨α / (α - 1), by positivity, fun X Δ hX hΔ0 hΔ1 => ?_⟩
      have h := integral_gCorrUnitU_rpow_delta_le hX hΔ0 hΔ1 hα
      dsimp only at h ⊢
      simp only [hlt, heq, ↓reduceIte] at h
      rw [min_eq_right hgt.le, sub_self, Real.rpow_zero, mul_one, max_eq_left (by linarith)]
      have h1 := h1_le_1log X hX
      have hnn : 0 ≤ (α / (α - 1)) * (Real.log X) ^ (α - 1) := by
        have : 0 ≤ Real.log X := Real.log_nonneg (by linarith); positivity
      calc (∫ v in (0 : ℝ)..Δ, (gCorrUnitU X v) ^ α) ≤ (α / (α - 1)) * (Real.log X) ^ (α - 1) := h
        _ ≤ (α / (α - 1)) * (1 + Real.log (Real.log X)) * (Real.log X) ^ (α - 1) := by nlinarith

private lemma one_add_log_sq_le_rpow_quarter_U {L : ℝ} (hL : 1 ≤ L) :
    (1 + Real.log L) ^ 2 ≤ 81 * L ^ ((1 : ℝ) / 4) := by
  have hLpos : 0 < L := by linarith
  have h1 : Real.log L ≤ 8 * L ^ ((1 : ℝ) / 8) := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos ((1 : ℝ) / 8))
    rw [Real.log_rpow hLpos] at hlog; linarith
  have h1le : 1 ≤ L ^ ((1 : ℝ) / 8) := Real.one_le_rpow hL (by norm_num)
  have hsum : 1 + Real.log L ≤ 9 * L ^ ((1 : ℝ) / 8) := by linarith
  have hsq : (1 + Real.log L) ^ 2 ≤ (9 * L ^ ((1 : ℝ) / 8)) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hL]) hsum 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hLpos.le]; norm_num

private lemma shell_exponent_collapse_three_le {m : ℝ} (hm : (1 + Real.sqrt 5) / 2 < m) :
    ∃ C > 0, ∀ (X Δ : ℝ), 3 ≤ X → 1 / (2 * Real.log X) ≤ Δ → Δ ≤ 1 / 2 →
      let L := Real.log X
      L ^ ((m - 1) ^ 2 + 1 / 2) * Δ ^ (m - m ^ 2 - 2) *
        ((∫ h1 in (0 : ℝ)..Δ, gCorrUnitU X h1 ^ (m / 2)) *
         (∫ h2 in (0 : ℝ)..Δ, gCorrUnitU X h2 ^ ((3 * m - 3) / 2)))
      ≤ C * (2 * Δ * L) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m + 1) := by
  have hm32 : (3 : ℝ) / 2 < m := by
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set α1 : ℝ := m / 2
  set α2 : ℝ := (3 * m - 3) / 2
  set μ1 : ℝ := min α1 1
  set ν1 : ℝ := max (α1 - 1) 0
  set μ2 : ℝ := min α2 1
  set ν2 : ℝ := max (α2 - 1) 0
  have hsum1 : μ1 + ν1 = α1 := by
    rcases le_total α1 1 with h | h
    · dsimp only [μ1, ν1]; rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · dsimp only [μ1, ν1]; rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hsum2 : μ2 + ν2 = α2 := by
    rcases le_total α2 1 with h | h
    · dsimp only [μ2, ν2]; rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · dsimp only [μ2, ν2]; rw [min_eq_right h, max_eq_left (by linarith)]; ring
  set Γ : ℝ := m ^ 2 - m + μ1 + μ2
  have hΓ2 : 2 ≤ Γ := by
    have hμ1 : 3 / 4 ≤ μ1 := le_min (by simp only [α1]; linarith) (by norm_num)
    have hμ2 : 3 / 4 ≤ μ2 := le_min (by simp only [α2]; linarith) (by norm_num)
    have hm2m : 3 / 4 < m ^ 2 - m := by nlinarith
    linarith
  obtain ⟨C1, hC1, h1⟩ := integral_gCorrUnitU_rpow_delta_unified (by simp only [α1]; linarith : 0 ≤ α1)
  obtain ⟨C2, hC2, h2⟩ := integral_gCorrUnitU_rpow_delta_unified (by simp only [α2]; linarith : 0 ≤ α2)
  refine ⟨C1 * C2 * 81 * (2 : ℝ) ^ Γ, by positivity, fun X Δ hX hΔL hΔ1 => ?_⟩
  dsimp only; set L := Real.log X
  have hL1 : 1 ≤ L := (log_gt_one_U hX).le
  have hLpos : 0 < L := by linarith
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔL
  have h2ΔL1 : 1 ≤ 2 * Δ * L := by
    have : 1 / (2 * L) * (2 * L) = 1 := by field_simp [hLpos.ne']
    nlinarith
  have hb1 := h1 X Δ hX hΔ0 (by linarith)
  have hb2 := h2 X Δ hX hΔ0 (by linarith)
  dsimp only at hb1 hb2
  have hlogX_pos : 0 < Real.log X := hLpos
  have hloglogX_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL1
  have hprod := mul_le_mul hb1 hb2
    (intervalIntegral.integral_nonneg hΔ0.le fun _ _ => Real.rpow_nonneg (gCorrUnitU_pos hX).le _)
    (by positivity)
  have hLexp : ((m - 1) ^ 2 + 1 / 2) + ν1 + ν2 + Γ = 2 * m ^ 2 - m := by
    have h12 : ν1 + ν2 + μ1 + μ2 = α1 + α2 := by linarith [hsum1, hsum2]
    calc ((m - 1) ^ 2 + 1 / 2) + ν1 + ν2 + Γ
        = ((m - 1) ^ 2 + 1 / 2) + (m ^ 2 - m) + (ν1 + ν2 + μ1 + μ2) := by simp only [Γ]; ring
      _ = ((m - 1) ^ 2 + 1 / 2) + (m ^ 2 - m) + (α1 + α2) := by rw [h12]
      _ = 2 * m ^ 2 - m := by simp only [α1, α2]; ring
  have hΔexp : (m - m ^ 2 - 2) + (1 - μ1) + (1 - μ2) = -Γ := by simp only [Γ]; ring
  calc L ^ ((m - 1) ^ 2 + 1 / 2) * Δ ^ (m - m ^ 2 - 2) *
        ((∫ h1 in (0 : ℝ)..Δ, gCorrUnitU X h1 ^ α1) * (∫ h2 in (0 : ℝ)..Δ, gCorrUnitU X h2 ^ α2))
      ≤ L ^ ((m - 1) ^ 2 + 1 / 2) * Δ ^ (m - m ^ 2 - 2) *
        ((C1 * (1 + Real.log L) * Δ ^ (1 - μ1) * L ^ ν1) *
         (C2 * (1 + Real.log L) * Δ ^ (1 - μ2) * L ^ ν2)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = C1 * C2 * (1 + Real.log L) ^ 2 * (2 : ℝ) ^ Γ * (2 * Δ * L) ^ (-Γ) * L ^ (2 * m ^ 2 - m) := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Δ) hLpos.le,
          Real.mul_rpow (by norm_num) hΔ0.le]
        have h2c : (2 : ℝ) ^ Γ * (2 : ℝ) ^ (-Γ) = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
        have hΔc : Δ ^ (m - m ^ 2 - 2) * Δ ^ (1 - μ1) * Δ ^ (1 - μ2) = Δ ^ (-Γ) := by
          rw [← Real.rpow_add hΔ0, ← Real.rpow_add hΔ0, hΔexp]
        have hLc : L ^ ((m - 1) ^ 2 + 1 / 2) * L ^ ν1 * L ^ ν2 = L ^ (-Γ) * L ^ (2 * m ^ 2 - m) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          congr 1; linarith
        calc L ^ ((m - 1) ^ 2 + 1 / 2) * Δ ^ (m - m ^ 2 - 2) *
              ((C1 * (1 + Real.log L) * Δ ^ (1 - μ1) * L ^ ν1) *
               (C2 * (1 + Real.log L) * Δ ^ (1 - μ2) * L ^ ν2))
            = C1 * C2 * (1 + Real.log L) ^ 2 * (L ^ ((m - 1) ^ 2 + 1 / 2) * L ^ ν1 * L ^ ν2) *
              (Δ ^ (m - m ^ 2 - 2) * Δ ^ (1 - μ1) * Δ ^ (1 - μ2)) := by ring
          _ = C1 * C2 * (1 + Real.log L) ^ 2 * (L ^ (-Γ) * L ^ (2 * m ^ 2 - m)) * Δ ^ (-Γ) := by
              rw [hLc, hΔc]
          _ = C1 * C2 * (1 + Real.log L) ^ 2 * ((2 : ℝ) ^ Γ * (2 : ℝ) ^ (-Γ)) *
              Δ ^ (-Γ) * L ^ (-Γ) * L ^ (2 * m ^ 2 - m) := by rw [h2c]; ring
          _ = C1 * C2 * (1 + Real.log L) ^ 2 * (2 : ℝ) ^ Γ *
              ((2 : ℝ) ^ (-Γ) * Δ ^ (-Γ) * L ^ (-Γ)) * L ^ (2 * m ^ 2 - m) := by ring
    _ ≤ C1 * C2 * (81 * L ^ ((1 : ℝ) / 4)) * (2 : ℝ) ^ Γ * (2 * Δ * L) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m) := by
        gcongr
        exact one_add_log_sq_le_rpow_quarter_U hL1
    _ ≤ C1 * C2 * 81 * (2 : ℝ) ^ Γ * (2 * Δ * L) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m + 1) := by
        have hLcomb : L ^ ((1 : ℝ) / 4) * L ^ (2 * m ^ 2 - m) ≤ L ^ (2 * m ^ 2 - m + 1) := by
          rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hrew : C1 * C2 * (81 * L ^ ((1 : ℝ) / 4)) * (2 : ℝ) ^ Γ * (2 * Δ * L) ^ (-(2 : ℝ)) *
              L ^ (2 * m ^ 2 - m) =
            (C1 * C2 * 81 * (2 : ℝ) ^ Γ * (2 * Δ * L) ^ (-(2 : ℝ))) *
              (L ^ ((1 : ℝ) / 4) * L ^ (2 * m ^ 2 - m)) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hLcomb (by positivity)

/-!
## 2. Identité algébrique 4 termes, Jensen/Hölder discret & intégral, partition dyadique
-/

/-- Identité algébrique exacte reliant `A^(m-1) B^(m-1) C^(1/2)` aux 4 couples d'exposants `(m/2, (3m-3)/2)`. -/
private lemma three_rpow_le_four_pairs {A B C m : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hm : 1 ≤ m) :
    A ^ (m - 1) * B ^ (m - 1) * C ^ ((1 : ℝ) / 2) ≤
      A ^ (m / 2) * B ^ ((3 * m - 3) / 2) +
      A ^ ((3 * m - 3) / 2) * B ^ (m / 2) +
      B ^ ((3 * m - 3) / 2) * C ^ (m / 2) +
      A ^ ((3 * m - 3) / 2) * C ^ (m / 2) := by
  have ht1 : 0 ≤ A ^ (m / 2) * B ^ ((3 * m - 3) / 2) := by positivity
  have ht2 : 0 ≤ A ^ ((3 * m - 3) / 2) * B ^ (m / 2) := by positivity
  have ht3 : 0 ≤ B ^ ((3 * m - 3) / 2) * C ^ (m / 2) := by positivity
  have ht4 : 0 ≤ A ^ ((3 * m - 3) / 2) * C ^ (m / 2) := by positivity
  have hmin : (A ≤ B ∧ A ≤ C) ∨ (B ≤ A ∧ B ≤ C) ∨ (C ≤ A ∧ C ≤ B) := by
    rcases le_total A B with hAB | hBA <;>
    rcases le_total A C with hAC | hCA <;>
    rcases le_total B C with hBC | hCB
    · exact Or.inl ⟨hAB, hAC⟩
    · exact Or.inl ⟨hAB, hAC⟩
    · exact Or.inr (Or.inr ⟨hCA, hCA.trans hAB⟩)
    · exact Or.inr (Or.inr ⟨hCA, hCB⟩)
    · exact Or.inr (Or.inl ⟨hBA, hBC⟩)
    · exact Or.inr (Or.inr ⟨le_trans hCB hBA, hCB⟩)
    · exact Or.inr (Or.inl ⟨hBA, hBC⟩)
    · exact Or.inr (Or.inr ⟨hCA, hCB⟩)
  rcases hmin with ⟨hAB, hAC⟩ | ⟨hBA, hBC⟩ | ⟨hCA, hCB⟩
  · have hA_split : A ^ (m - 1) = A ^ ((m - 1) / 2) * A ^ ((m - 1) / 2) := by
      rw [← Real.rpow_add hA]; congr 1; ring
    have h1 : A ^ ((m - 1) / 2) ≤ B ^ ((m - 1) / 2) := Real.rpow_le_rpow hA.le hAB (by linarith)
    have h2 : A ^ ((m - 1) / 2) ≤ C ^ ((m - 1) / 2) := Real.rpow_le_rpow hA.le hAC (by linarith)
    have hle : A ^ (m - 1) * B ^ (m - 1) * C ^ ((1 : ℝ) / 2) ≤
        B ^ ((3 * m - 3) / 2) * C ^ (m / 2) := by
      calc A ^ (m - 1) * B ^ (m - 1) * C ^ ((1 : ℝ) / 2)
          = (A ^ ((m - 1) / 2) * B ^ (m - 1)) * (A ^ ((m - 1) / 2) * C ^ ((1 : ℝ) / 2)) := by
            rw [hA_split]; ring
        _ ≤ (B ^ ((m - 1) / 2) * B ^ (m - 1)) * (C ^ ((m - 1) / 2) * C ^ ((1 : ℝ) / 2)) := by
            gcongr
        _ = B ^ ((3 * m - 3) / 2) * C ^ (m / 2) := by
            rw [← Real.rpow_add hB, ← Real.rpow_add hC]; congr 2 <;> ring
    linarith
  · have hB_split : B ^ (m - 1) = B ^ ((m - 1) / 2) * B ^ ((m - 1) / 2) := by
      rw [← Real.rpow_add hB]; congr 1; ring
    have h1 : B ^ ((m - 1) / 2) ≤ A ^ ((m - 1) / 2) := Real.rpow_le_rpow hB.le hBA (by linarith)
    have h2 : B ^ ((m - 1) / 2) ≤ C ^ ((m - 1) / 2) := Real.rpow_le_rpow hB.le hBC (by linarith)
    have hle : A ^ (m - 1) * B ^ (m - 1) * C ^ ((1 : ℝ) / 2) ≤
        A ^ ((3 * m - 3) / 2) * C ^ (m / 2) := by
      calc A ^ (m - 1) * B ^ (m - 1) * C ^ ((1 : ℝ) / 2)
          = (B ^ ((m - 1) / 2) * A ^ (m - 1)) * (B ^ ((m - 1) / 2) * C ^ ((1 : ℝ) / 2)) := by
            rw [hB_split]; ring
        _ ≤ (A ^ ((m - 1) / 2) * A ^ (m - 1)) * (C ^ ((m - 1) / 2) * C ^ ((1 : ℝ) / 2)) := by
            gcongr
        _ = A ^ ((3 * m - 3) / 2) * C ^ (m / 2) := by
            rw [← Real.rpow_add hA, ← Real.rpow_add hC]; congr 2 <;> ring
    linarith
  · have hC_split : C ^ ((1 : ℝ) / 2) = C ^ ((1 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hC]; norm_num
    have h1 : C ^ ((1 : ℝ) / 4) ≤ A ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hC.le hCA (by norm_num)
    have h2 : C ^ ((1 : ℝ) / 4) ≤ B ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hC.le hCB (by norm_num)
    have hmid : A ^ (m - 1) * B ^ (m - 1) * C ^ ((1 : ℝ) / 2) ≤
        A ^ (m - 3 / 4) * B ^ (m - 3 / 4) := by
      calc A ^ (m - 1) * B ^ (m - 1) * C ^ ((1 : ℝ) / 2)
          = (A ^ (m - 1) * C ^ ((1 : ℝ) / 4)) * (B ^ (m - 1) * C ^ ((1 : ℝ) / 4)) := by
            rw [hC_split]; ring
        _ ≤ (A ^ (m - 1) * A ^ ((1 : ℝ) / 4)) * (B ^ (m - 1) * B ^ ((1 : ℝ) / 4)) := by
            gcongr
        _ = A ^ (m - 3 / 4) * B ^ (m - 3 / 4) := by
            rw [← Real.rpow_add hA, ← Real.rpow_add hB]; congr 2 <;> ring
    set u := A ^ (m / 2) * B ^ ((3 * m - 3) / 2)
    set v := A ^ ((3 * m - 3) / 2) * B ^ (m / 2)
    have huv : (A ^ (m - 3 / 4) * B ^ (m - 3 / 4)) ^ 2 = u * v := by
      have hA2 : (A ^ (m - 3 / 4)) ^ 2 = A ^ (m / 2) * A ^ ((3 * m - 3) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA.le, ← Real.rpow_add hA]
        congr 1; push_cast; ring
      have hB2 : (B ^ (m - 3 / 4)) ^ 2 = B ^ ((3 * m - 3) / 2) * B ^ (m / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB.le, ← Real.rpow_add hB]
        congr 1; push_cast; ring
      calc (A ^ (m - 3 / 4) * B ^ (m - 3 / 4)) ^ 2
          = (A ^ (m - 3 / 4)) ^ 2 * (B ^ (m - 3 / 4)) ^ 2 := mul_pow _ _ 2
        _ = (A ^ (m / 2) * A ^ ((3 * m - 3) / 2)) * (B ^ ((3 * m - 3) / 2) * B ^ (m / 2)) := by
            rw [hA2, hB2]
        _ = u * v := by dsimp only [u, v]; ring
    have hle_uv : A ^ (m - 3 / 4) * B ^ (m - 3 / 4) ≤ u + v := by
      have hsq : (A ^ (m - 3 / 4) * B ^ (m - 3 / 4)) ^ 2 ≤ (u + v) ^ 2 := by
        rw [huv]; nlinarith [ht1, ht2]
      exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg ht1 ht2) hsq
    linarith

private lemma young_tangent_U {x c p : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hp : 1 ≤ p) :
    p * x * c ^ (p - 1) ≤ x ^ p + (p - 1) * c ^ p := by
  have hp_pos : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp
    linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hx p) (Real.rpow_nonneg hc p) (by ring)
  have h1 : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have h2 : (c ^ p) ^ (1 - 1 / p) = c ^ (p - 1) := by
    rw [← Real.rpow_mul hc]; congr 1; field_simp [hp_pos.ne']
  rw [h1, h2] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp_pos.le
  have hrhs : p * (1 / p * x ^ p + (1 - 1 / p) * c ^ p) = x ^ p + (p - 1) * c ^ p := by
    field_simp [hp_pos.ne']
  linarith

private lemma rpow_finset_sum_weighted_le {S : Finset ℕ} {a w : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (ha : ∀ r ∈ S, 0 ≤ a r) (hw : ∀ r ∈ S, 0 < w r) (hW : 0 < ∑ r ∈ S, w r) :
    (∑ r ∈ S, a r) ^ p ≤
      (∑ r ∈ S, w r) ^ (p - 1) * ∑ r ∈ S, (a r / w r) ^ p * w r := by
  set A : ℝ := ∑ r ∈ S, a r
  set W : ℝ := ∑ r ∈ S, w r
  have hA_nn : 0 ≤ A := Finset.sum_nonneg ha
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (by linarith)]
    exact mul_nonneg (Real.rpow_nonneg hW.le _)
      (Finset.sum_nonneg fun r hr => mul_nonneg (Real.rpow_nonneg (div_nonneg (ha r hr) (hw r hr).le) p)
        (hw r hr).le)
  · set c : ℝ := A / W
    have hc_pos : 0 < c := div_pos hA_pos hW
    have hsum_le : p * c ^ (p - 1) * A ≤
        (∑ r ∈ S, (a r / w r) ^ p * w r) + (p - 1) * c ^ p * W := by
      calc p * c ^ (p - 1) * A = ∑ r ∈ S, p * (a r / w r) * c ^ (p - 1) * w r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hwr : w r ≠ 0 := (hw r hr).ne'
            field_simp [hwr]
        _ ≤ ∑ r ∈ S, ((a r / w r) ^ p + (p - 1) * c ^ p) * w r := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact mul_le_mul_of_nonneg_right
              (young_tangent_U (div_nonneg (ha r hr) (hw r hr).le) hc_pos.le hp) (hw r hr).le
        _ = (∑ r ∈ S, (a r / w r) ^ p * w r) + (p - 1) * c ^ p * W := by
            have hrew : ∀ r ∈ S, ((a r / w r) ^ p + (p - 1) * c ^ p) * w r =
                (a r / w r) ^ p * w r + (p - 1) * c ^ p * w r := fun r _ => by ring
            rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hWp : W ^ p = W ^ (p - 1) * W := by
      have h1 := Real.rpow_add hW (p - 1) (1 : ℝ)
      rw [Real.rpow_one, sub_add_cancel] at h1
      exact h1
    have hcp : c ^ p * W = A ^ p / W ^ (p - 1) := by
      dsimp only [c]
      rw [Real.div_rpow hA_pos.le hW.le, div_mul_eq_mul_div, hWp,
        mul_div_mul_right _ _ hW.ne']
    have hAp : A ^ (p - 1) * A = A ^ p := by
      have h1 := Real.rpow_add hA_pos (p - 1) (1 : ℝ)
      rw [Real.rpow_one, sub_add_cancel] at h1
      exact h1.symm
    have hcp1 : c ^ (p - 1) * A = A ^ p / W ^ (p - 1) := by
      dsimp only [c]
      rw [Real.div_rpow hA_pos.le hW.le, div_mul_eq_mul_div, hAp]
    have hdiv_le : A ^ p / W ^ (p - 1) ≤ ∑ r ∈ S, (a r / w r) ^ p * w r := by
      have h1 : p * c ^ (p - 1) * A = p * (A ^ p / W ^ (p - 1)) := by
        rw [mul_assoc, hcp1]
      have h2 : (p - 1) * c ^ p * W = (p - 1) * (A ^ p / W ^ (p - 1)) := by
        rw [mul_assoc, hcp]
      linarith
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hW (p - 1))).mp hdiv_le).trans_eq (mul_comm _ _)

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    (∑ s ∈ Finset.range K, q ^ s) ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1q]
  have h := geom_sum_mul q K
  have hneg : (∑ s ∈ Finset.range K, q ^ s) * (1 - q) =
      -((∑ s ∈ Finset.range K, q ^ s) * (q - 1)) := by ring
  linarith [pow_nonneg hq0 K]

private lemma rpow_integral_Icc_le {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hf_int : MeasureTheory.IntegrableOn f (Set.Icc a b))
    (hfp_int : MeasureTheory.IntegrableOn (fun t => f t ^ p) (Set.Icc a b)) :
    (∫ t in Set.Icc a b, f t) ^ p ≤ (b - a) ^ (p - 1) * ∫ t in Set.Icc a b, f t ^ p := by
  set A : ℝ := ∫ t in Set.Icc a b, f t
  set W : ℝ := b - a
  have hW_pos : 0 < W := sub_pos.mpr hab
  have hW_eq : (∫ _t in Set.Icc a b, (1 : ℝ)) = W := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hA_nn : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Icc hf_nn
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (by linarith)]
    exact mul_nonneg (Real.rpow_nonneg hW_pos.le _)
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t ht =>
        Real.rpow_nonneg (hf_nn t ht) p)
  · set c : ℝ := A / W
    have hc_pos : 0 < c := div_pos hA_pos hW_pos
    have hint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a b) :=
      continuousOn_const.integrableOn_Icc
    have hpt : ∀ t ∈ Set.Icc a b, p * c ^ (p - 1) * f t ≤ f t ^ p + (p - 1) * c ^ p * 1 := by
      intro t ht; have := young_tangent_U (hf_nn t ht) hc_pos.le hp; linarith
    have hmono := MeasureTheory.setIntegral_mono_on (hf_int.const_mul _)
      (hfp_int.add (hint1.const_mul _)) measurableSet_Icc hpt
    simp only [Pi.add_apply] at hmono
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hfp_int (hint1.const_mul _),
      MeasureTheory.integral_const_mul, hW_eq] at hmono
    have hWp : W ^ p = W ^ (p - 1) * W := by
      have h1 := Real.rpow_add hW_pos (p - 1) (1 : ℝ)
      rw [Real.rpow_one, sub_add_cancel] at h1
      exact h1
    have hcp : c ^ p * W = A ^ p / W ^ (p - 1) := by
      dsimp only [c]
      rw [Real.div_rpow hA_pos.le hW_pos.le, div_mul_eq_mul_div, hWp,
        mul_div_mul_right _ _ hW_pos.ne']
    have hAp : A ^ (p - 1) * A = A ^ p := by
      have h1 := Real.rpow_add hA_pos (p - 1) (1 : ℝ)
      rw [Real.rpow_one, sub_add_cancel] at h1
      exact h1.symm
    have hcp1 : c ^ (p - 1) * A = A ^ p / W ^ (p - 1) := by
      dsimp only [c]
      rw [Real.div_rpow hA_pos.le hW_pos.le, div_mul_eq_mul_div, hAp]
    have hdiv_le : A ^ p / W ^ (p - 1) ≤ ∫ t in Set.Icc a b, f t ^ p := by
      have h1 : p * c ^ (p - 1) * A = p * (A ^ p / W ^ (p - 1)) := by rw [mul_assoc, hcp1]
      have h2 : (p - 1) * c ^ p * W = (p - 1) * (A ^ p / W ^ (p - 1)) := by rw [mul_assoc, hcp]
      linarith
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hW_pos (p - 1))).mp hdiv_le).trans_eq (mul_comm _ _)

private lemma integral_Icc_zero_one_eq_core_add_shells {f : ℝ → ℝ}
    (hf : Continuous f) (K : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) 1, f t) =
      (∫ t in Set.Icc (0 : ℝ) (1 / (2 : ℝ) ^ K), f t) +
        ∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (1 / (2 : ℝ) ^ r) (1 / (2 : ℝ) ^ (r - 1)), f t := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]
    have h1 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 1) := by positivity
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k := by
      rw [one_div, one_div]
      exact inv_anti₀ (by positivity) (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
    have hsplit : (∫ t in Set.Icc (0 : ℝ) (1 / (2 : ℝ) ^ k), f t) =
        (∫ t in Set.Icc (0 : ℝ) (1 / (2 : ℝ) ^ (k + 1)), f t) +
        ∫ t in Set.Icc (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k), f t := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (le_trans h1 h2),
        ← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
    linarith

private lemma integral_shifted_gCorrUnitU_shell {X Δ a α : ℝ} (hX : 3 ≤ X)
    (hΔ : 0 < Δ) (ha : a ∈ Set.Icc Δ (2 * Δ)) (hα : 0 ≤ α) :
    (∫ t in Set.Icc Δ (2 * Δ), (gCorrUnitU X |t - a|) ^ α) ≤
      2 * ∫ h in (0 : ℝ)..Δ, (gCorrUnitU X h) ^ α := by
  have hsub : Set.Icc Δ (2 * Δ) ⊆ Set.Icc (a - Δ) (a + Δ) := fun t ht =>
    ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.1]⟩
  have hmono : (∫ t in Set.Icc Δ (2 * Δ), (gCorrUnitU X |t - a|) ^ α) ≤
      ∫ t in Set.Icc (a - Δ) (a + Δ), (gCorrUnitU X |t - a|) ^ α :=
    MeasureTheory.setIntegral_mono_set (integrableOn_gCorrUnitU_rpow hX hα)
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (gCorrUnitU_pos hX).le α)
      (Filter.Eventually.of_forall hsub)
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => (gCorrUnitU X |u|) ^ α) a (a := a - Δ) (b := a + Δ)
  rw [show a - Δ - a = -Δ by ring, show a + Δ - a = Δ by ring] at hshift
  rw [hshift]
  have hi1 : IntervalIntegrable (fun u : ℝ => (gCorrUnitU X |u|) ^ α) MeasureTheory.volume (-Δ) 0 := by
    have h := integrableOn_gCorrUnitU_rpow (X := X) (a := 0) (α := α) (c := -Δ) (d := 0) hX hα
    simp only [sub_zero] at h
    rw [← Set.uIcc_of_le (by linarith : (-Δ : ℝ) ≤ 0)] at h
    exact h.intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ => (gCorrUnitU X |u|) ^ α) MeasureTheory.volume 0 Δ := by
    have h := integrableOn_gCorrUnitU_rpow (X := X) (a := 0) (α := α) (c := 0) (d := Δ) hX hα
    simp only [sub_zero] at h
    rw [← Set.uIcc_of_le hΔ.le] at h
    exact h.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hsym : (∫ u in (-Δ)..0, (gCorrUnitU X |u|) ^ α) = ∫ u in (0 : ℝ)..Δ, (gCorrUnitU X |u|) ^ α := by
    have hneg := intervalIntegral.integral_comp_neg (fun u : ℝ => (gCorrUnitU X |u|) ^ α)
      (a := -Δ) (b := (0 : ℝ))
    simpa [abs_neg] using hneg
  have hpos_int : (∫ u in (0 : ℝ)..Δ, (gCorrUnitU X |u|) ^ α) = ∫ u in (0 : ℝ)..Δ, (gCorrUnitU X u) ^ α :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le hΔ.le] at hu
      rw [abs_of_nonneg hu.1]
  rw [hsym, hpos_int]; ring

/-!
## 3. Hypothèses 1-point & 3-points depuis `harper_loop_assembly` et preuve de `UnitIntervalMomentBound`
-/

/-- Spécialisation 1-point de `harper_loop_assembly` sur la boîte centrale `[0, 1 / log X]`. -/
def ShiftedMoment1CoreBound (classSupport : ℝ → Finset ℕ) (L8 : ℕ → ℝ → ℂ) (m : ℝ) : Prop :=
  ∃ C1 > 0, ∀ (X : ℝ), 3 ≤ X → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / Real.log X →
    (∑ d0 ∈ classSupport X, ‖L8 d0 t‖ ^ (2 * m)) ≤ C1 * X * (Real.log X) ^ (2 * m ^ 2 + m)

/-- Spécialisation 3-points `(2m - 2, 1, 1)` de `harper_loop_assembly` sur `[0, 1]`. -/
def ShiftedMoments3UnitBound (classSupport : ℝ → Finset ℕ) (L8 : ℕ → ℝ → ℂ) (m : ℝ) : Prop :=
  ∃ C0 > 0, ∀ (X : ℝ), 3 ≤ X → ∀ t0 t1 t2 : ℝ,
    0 ≤ t0 → t0 ≤ 1 → 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 →
    (∑ d0 ∈ classSupport X,
      ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖)
    ≤ C0 * X * (Real.log X) ^ ((m - 1) ^ 2 + 1 / 2) *
      (gCorrGZU X (2 * t0)) ^ (m ^ 2 - m) *
      (gCorrGZU X (2 * t1)) ^ ((3 : ℝ) / 4) *
      (gCorrGZU X (2 * t2)) ^ ((3 : ℝ) / 4) *
      (gCorrGZU X |t0 - t1| * gCorrGZU X (t0 + t1)) ^ (m - 1) *
      (gCorrGZU X |t0 - t2| * gCorrGZU X (t0 + t2)) ^ (m - 1) *
      (gCorrGZU X |t1 - t2| * gCorrGZU X (t1 + t2)) ^ ((1 : ℝ) / 2)

/-- Borne sur une coquille dyadique `[Δ, 2Δ]` (`1 / (2 log X) ≤ Δ ≤ 1/2`) :
produit exactement le facteur `(2 * Δ * L)^(-2) * L^(2m² - m + 1)`. -/
theorem shell_moment_k2_le
    {classSupport : ℝ → Finset ℕ} {L8 : ℕ → ℝ → ℂ} {m : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m)
    (hshift3 : ShiftedMoments3UnitBound classSupport L8 m)
    (hcont : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, Continuous (fun t => ‖L8 d0 t‖)) :
    ∃ C > 0, ∀ (X Δ : ℝ), 3 ≤ X → 1 / (2 * Real.log X) ≤ Δ → Δ ≤ 1 / 2 →
      (∑ d0 ∈ classSupport X, (∫ t in Set.Icc Δ (2 * Δ), ‖L8 d0 t‖) ^ (2 * m)) ≤
        C * X * (2 * Δ * Real.log X) ^ (-(2 : ℝ)) * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
  have hm32 : (3 : ℝ) / 2 < m := by
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨C0, hC0, hsh⟩ := hshift3
  obtain ⟨Cshell, hCshell, hcollapse⟩ := shell_exponent_collapse_three_le hm
  refine ⟨16 * C0 * Cshell, by positivity, fun X Δ hX hΔL hΔ1 => ?_⟩
  set L : ℝ := Real.log X
  have hL1 : 1 < L := log_gt_one_U hX
  have hLpos : 0 < L := by linarith
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔL
  set I1 : ℝ := ∫ h in (0 : ℝ)..Δ, (gCorrUnitU X h) ^ (m / 2)
  set I2 : ℝ := ∫ h in (0 : ℝ)..Δ, (gCorrUnitU X h) ^ ((3 * m - 3) / 2)
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hΔpos.le
    fun _ _ => Real.rpow_nonneg (gCorrUnitU_pos hX).le _
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hΔpos.le
    fun _ _ => Real.rpow_nonneg (gCorrUnitU_pos hX).le _
  set s : Set ℝ := Set.Icc Δ (2 * Δ)
  have hsingle : ∀ d0 ∈ classSupport X,
      (∫ t in s, ‖L8 d0 t‖) ^ (2 * m) ≤
      Δ ^ (2 * m - 3) * ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
        ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖ := by
    intro d0 hd0
    set A : ℝ := ∫ t in s, ‖L8 d0 t‖
    have hA_nn : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    have hA_split : A ^ (2 * m) = A ^ (2 * m - 2) * A * A := by
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · rw [← hA0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
      · have h2m : (2 : ℝ) * m = (2 * m - 2) + 1 + 1 := by ring
        conv_lhs => rw [h2m, Real.rpow_add hA_pos, Real.rpow_add hA_pos, Real.rpow_one]
    have hf_int : MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖) s :=
      (hcont X hX d0 hd0).continuousOn.integrableOn_Icc
    have hfp_int : MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖ ^ (2 * m - 2)) s :=
      ((hcont X hX d0 hd0).rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_Icc
    have hjen := rpow_integral_Icc_le (by linarith : Δ < 2 * Δ) (by linarith : 1 ≤ 2 * m - 2)
      (fun _ _ => norm_nonneg _) hf_int hfp_int
    rw [show 2 * Δ - Δ = Δ by ring, show 2 * m - 2 - 1 = 2 * m - 3 by ring] at hjen
    have htriple :
        (∫ t0 in s, ‖L8 d0 t0‖ ^ (2 * m - 2)) * A * A =
        ∫ t0 in s, ∫ t1 in s, ∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖ := by
      have h2 : ∀ t0 t1 : ℝ,
          (∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
          (‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖) * A := fun t0 t1 => by
        rw [MeasureTheory.integral_const_mul]
      have h1 : ∀ t0 : ℝ,
          (∫ t1 in s, ∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
          ‖L8 d0 t0‖ ^ (2 * m - 2) * A * A := fun t0 => by
        simp_rw [h2 t0]
        rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      simp_rw [h1]
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
    rw [hA_split, ← htriple]
    calc A ^ (2 * m - 2) * A * A
        ≤ (Δ ^ (2 * m - 3) * ∫ t0 in s, ‖L8 d0 t0‖ ^ (2 * m - 2)) * A * A := by gcongr
      _ = Δ ^ (2 * m - 3) * ((∫ t0 in s, ‖L8 d0 t0‖ ^ (2 * m - 2)) * A * A) := by ring
  have hf_int : ∀ d0 ∈ classSupport X, MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖) s :=
    fun d0 hd0 => (hcont X hX d0 hd0).continuousOn.integrableOn_Icc
  have hfp_int : ∀ d0 ∈ classSupport X, MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖ ^ (2 * m - 2)) s :=
    fun d0 hd0 => ((hcont X hX d0 hd0).rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_Icc
  have hswap :
      (∑ d0 ∈ classSupport X, ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
        ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
      ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
        ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖ := by
    have h2 : ∀ d0 ∈ classSupport X, ∀ t0 t1 : ℝ,
        (∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
        (‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖) * ∫ t2 in s, ‖L8 d0 t2‖ :=
      fun _ _ _ _ => MeasureTheory.integral_const_mul _ _
    have h1 : ∀ d0 ∈ classSupport X, ∀ t0 : ℝ,
        (∫ t1 in s, ∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
        ((∫ t1 in s, ‖L8 d0 t1‖) * (∫ t2 in s, ‖L8 d0 t2‖)) * ‖L8 d0 t0‖ ^ (2 * m - 2) := by
      intro d0 hd0 t0; simp_rw [h2 d0 hd0 t0]
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring
    have hint0 : ∀ d0 ∈ classSupport X, MeasureTheory.IntegrableOn
        (fun t0 => ∫ t1 in s, ∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) s := by
      intro d0 hd0; simp_rw [h1 d0 hd0]; exact (hfp_int d0 hd0).const_mul _
    rw [← MeasureTheory.integral_finsetSum _ hint0]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t0 _ => ?_
    have hint1 : ∀ d0 ∈ classSupport X, MeasureTheory.IntegrableOn
        (fun t1 => ∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) s := by
      intro d0 hd0
      have : (fun t1 => ∫ t2 in s, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
          fun t1 => (‖L8 d0 t0‖ ^ (2 * m - 2) * ∫ t2 in s, ‖L8 d0 t2‖) * ‖L8 d0 t1‖ := by
        ext t1; rw [h2 d0 hd0 t0 t1]; ring
      rw [this]; exact (hf_int d0 hd0).const_mul _
    rw [← MeasureTheory.integral_finsetSum _ hint1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t1 _ => ?_
    have hint2 : ∀ d0 ∈ classSupport X, MeasureTheory.IntegrableOn
        (fun t2 => ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) s :=
      fun d0 hd0 => (hf_int d0 hd0).const_mul _
    exact (MeasureTheory.integral_finsetSum _ hint2).symm
  set K0 : ℝ := C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) * Δ ^ (-(m ^ 2 + m))
  have hK0_nn : 0 ≤ K0 := by positivity
  let G : ℝ → ℝ → ℝ → ℝ := fun t0 t1 t2 =>
    (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) +
    (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t0 - t2|) ^ (m / 2) +
    (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2) +
    (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)
  have hpt : ∀ t0 ∈ s, ∀ t1 ∈ s, ∀ t2 ∈ s,
      (∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) ≤
      K0 * G t0 t1 t2 := by
    intro t0 ht0 t1 ht1 t2 ht2
    have hsh0 := hsh X hX t0 t1 t2 (by linarith [ht0.1]) (by linarith [ht0.2])
      (by linarith [ht1.1]) (by linarith [ht1.2]) (by linarith [ht2.1]) (by linarith [ht2.2])
    have hg2t0 : gCorrGZU X (2 * t0) ≤ Δ⁻¹ :=
      gCorrGZU_le_inv_delta hX hΔL (by linarith [ht0.1]) (by linarith [ht0.2])
    have hg2t1 : gCorrGZU X (2 * t1) ≤ Δ⁻¹ :=
      gCorrGZU_le_inv_delta hX hΔL (by linarith [ht1.1]) (by linarith [ht1.2])
    have hg2t2 : gCorrGZU X (2 * t2) ≤ Δ⁻¹ :=
      gCorrGZU_le_inv_delta hX hΔL (by linarith [ht2.1]) (by linarith [ht2.2])
    have hgp01 : gCorrGZU X (t0 + t1) ≤ Δ⁻¹ :=
      gCorrGZU_le_inv_delta hX hΔL (by linarith [ht0.1, ht1.1]) (by linarith [ht0.2, ht1.2])
    have hgp02 : gCorrGZU X (t0 + t2) ≤ Δ⁻¹ :=
      gCorrGZU_le_inv_delta hX hΔL (by linarith [ht0.1, ht2.1]) (by linarith [ht0.2, ht2.2])
    have hgp12 : gCorrGZU X (t1 + t2) ≤ Δ⁻¹ :=
      gCorrGZU_le_inv_delta hX hΔL (by linarith [ht1.1, ht2.1]) (by linarith [ht1.2, ht2.2])
    have hgm01 : gCorrGZU X |t0 - t1| = gCorrUnitU X |t0 - t1| :=
      gCorrGZU_eq_gCorrUnitU_of_le_one (abs_le.mpr ⟨by linarith [ht0.1, ht1.2], by linarith [ht0.2, ht1.1]⟩)
    have hgm02 : gCorrGZU X |t0 - t2| = gCorrUnitU X |t0 - t2| :=
      gCorrGZU_eq_gCorrUnitU_of_le_one (abs_le.mpr ⟨by linarith [ht0.1, ht2.2], by linarith [ht0.2, ht2.1]⟩)
    have hgm12 : gCorrGZU X |t1 - t2| = gCorrUnitU X |t1 - t2| :=
      gCorrGZU_eq_gCorrUnitU_of_le_one (abs_le.mpr ⟨by linarith [ht1.1, ht2.2], by linarith [ht1.2, ht2.1]⟩)
    have hΔ_comb :
        (Δ⁻¹) ^ (m ^ 2 - m) * (Δ⁻¹) ^ ((3 : ℝ) / 4) * (Δ⁻¹) ^ ((3 : ℝ) / 4) *
        (Δ⁻¹) ^ (m - 1) * (Δ⁻¹) ^ (m - 1) * (Δ⁻¹) ^ ((1 : ℝ) / 2) = Δ ^ (-(m ^ 2 + m)) := by
      rw [← Real.rpow_add (inv_pos.mpr hΔpos), ← Real.rpow_add (inv_pos.mpr hΔpos),
        ← Real.rpow_add (inv_pos.mpr hΔpos), ← Real.rpow_add (inv_pos.mpr hΔpos),
        ← Real.rpow_add (inv_pos.mpr hΔpos), Real.inv_rpow hΔpos.le, ← Real.rpow_neg hΔpos.le]
      congr 1; ring
    have h1 :
        C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
          (gCorrGZU X (2 * t0)) ^ (m ^ 2 - m) *
          (gCorrGZU X (2 * t1)) ^ ((3 : ℝ) / 4) *
          (gCorrGZU X (2 * t2)) ^ ((3 : ℝ) / 4) *
          (gCorrGZU X |t0 - t1| * gCorrGZU X (t0 + t1)) ^ (m - 1) *
          (gCorrGZU X |t0 - t2| * gCorrGZU X (t0 + t2)) ^ (m - 1) *
          (gCorrGZU X |t1 - t2| * gCorrGZU X (t1 + t2)) ^ ((1 : ℝ) / 2) ≤
        K0 * ((gCorrUnitU X |t0 - t1|) ^ (m - 1) * (gCorrUnitU X |t0 - t2|) ^ (m - 1) *
          (gCorrUnitU X |t1 - t2|) ^ ((1 : ℝ) / 2)) := by
      rw [hgm01, hgm02, hgm12,
        Real.mul_rpow (gCorrUnitU_pos hX).le (gCorrGZU_pos hX).le,
        Real.mul_rpow (gCorrUnitU_pos hX).le (gCorrGZU_pos hX).le,
        Real.mul_rpow (gCorrUnitU_pos hX).le (gCorrGZU_pos hX).le]
      have hstep :
          C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
            (gCorrGZU X (2 * t0)) ^ (m ^ 2 - m) *
            (gCorrGZU X (2 * t1)) ^ ((3 : ℝ) / 4) *
            (gCorrGZU X (2 * t2)) ^ ((3 : ℝ) / 4) *
            ((gCorrUnitU X |t0 - t1|) ^ (m - 1) * (gCorrGZU X (t0 + t1)) ^ (m - 1)) *
            ((gCorrUnitU X |t0 - t2|) ^ (m - 1) * (gCorrGZU X (t0 + t2)) ^ (m - 1)) *
            ((gCorrUnitU X |t1 - t2|) ^ ((1 : ℝ) / 2) * (gCorrGZU X (t1 + t2)) ^ ((1 : ℝ) / 2)) ≤
          C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
            (Δ⁻¹) ^ (m ^ 2 - m) * (Δ⁻¹) ^ ((3 : ℝ) / 4) * (Δ⁻¹) ^ ((3 : ℝ) / 4) *
            ((gCorrUnitU X |t0 - t1|) ^ (m - 1) * (Δ⁻¹) ^ (m - 1)) *
            ((gCorrUnitU X |t0 - t2|) ^ (m - 1) * (Δ⁻¹) ^ (m - 1)) *
            ((gCorrUnitU X |t1 - t2|) ^ ((1 : ℝ) / 2) * (Δ⁻¹) ^ ((1 : ℝ) / 2)) := by
        have hg0 := (gCorrGZU_pos (u := 2 * t0) hX).le
        have hg1 := (gCorrGZU_pos (u := 2 * t1) hX).le
        have hg2 := (gCorrGZU_pos (u := 2 * t2) hX).le
        have hgp0 := (gCorrGZU_pos (u := t0 + t1) hX).le
        have hgp1 := (gCorrGZU_pos (u := t0 + t2) hX).le
        have hgp2 := (gCorrGZU_pos (u := t1 + t2) hX).le
        have hu0 := (gCorrUnitU_pos (u := |t0 - t1|) hX).le
        have hu1 := (gCorrUnitU_pos (u := |t0 - t2|) hX).le
        have hu2 := (gCorrUnitU_pos (u := |t1 - t2|) hX).le
        have hm2m : 0 ≤ m ^ 2 - m := by nlinarith
        have hm1 : 0 ≤ m - 1 := by linarith
        gcongr
      refine hstep.trans_eq ?_
      calc C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
            (Δ⁻¹) ^ (m ^ 2 - m) * (Δ⁻¹) ^ ((3 : ℝ) / 4) * (Δ⁻¹) ^ ((3 : ℝ) / 4) *
            ((gCorrUnitU X |t0 - t1|) ^ (m - 1) * (Δ⁻¹) ^ (m - 1)) *
            ((gCorrUnitU X |t0 - t2|) ^ (m - 1) * (Δ⁻¹) ^ (m - 1)) *
            ((gCorrUnitU X |t1 - t2|) ^ ((1 : ℝ) / 2) * (Δ⁻¹) ^ ((1 : ℝ) / 2))
          = (C0 * X * L ^ ((m - 1) ^ 2 + 1 / 2) *
              ((Δ⁻¹) ^ (m ^ 2 - m) * (Δ⁻¹) ^ ((3 : ℝ) / 4) * (Δ⁻¹) ^ ((3 : ℝ) / 4) *
                (Δ⁻¹) ^ (m - 1) * (Δ⁻¹) ^ (m - 1) * (Δ⁻¹) ^ ((1 : ℝ) / 2))) *
            ((gCorrUnitU X |t0 - t1|) ^ (m - 1) * (gCorrUnitU X |t0 - t2|) ^ (m - 1) *
              (gCorrUnitU X |t1 - t2|) ^ ((1 : ℝ) / 2)) := by ring
        _ = K0 * ((gCorrUnitU X |t0 - t1|) ^ (m - 1) * (gCorrUnitU X |t0 - t2|) ^ (m - 1) *
              (gCorrUnitU X |t1 - t2|) ^ ((1 : ℝ) / 2)) := by rw [hΔ_comb]
    refine hsh0.trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (three_rpow_le_four_pairs (gCorrUnitU_pos hX) (gCorrUnitU_pos hX) (gCorrUnitU_pos hX) (by linarith))
      hK0_nn
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict s) :=
    ⟨by simp [s, Real.volume_Icc]⟩
  have hint_G_t2 : ∀ t0 t1 : ℝ, MeasureTheory.IntegrableOn (fun t2 => K0 * G t0 t1 t2) s := by
    intro t0 t1
    have h1' : MeasureTheory.IntegrableOn
        (fun t2 => (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2)) s :=
      (integrableOn_gCorrUnitU_rpow' (X := X) (a := t0) (α := (3 * m - 3) / 2)
        (c := Δ) (d := 2 * Δ) hX (by linarith)).const_mul _
    have h2' : MeasureTheory.IntegrableOn
        (fun t2 => (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t0 - t2|) ^ (m / 2)) s :=
      (integrableOn_gCorrUnitU_rpow' (X := X) (a := t0) (α := m / 2)
        (c := Δ) (d := 2 * Δ) hX (by linarith)).const_mul _
    have h4' : MeasureTheory.IntegrableOn
        (fun t2 => (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) s :=
      (integrableOn_gCorrUnitU_rpow' (X := X) (a := t1) (α := m / 2)
        (c := Δ) (d := 2 * Δ) hX (by linarith)).const_mul _
    have h3 : MeasureTheory.IntegrableOn
        (fun t2 => (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) s := by
      have hm3 : Measurable (fun t2 : ℝ =>
          (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) :=
        (((measurable_gCorrUnitU X).comp (measurable_abs_sub_t t0)).pow_const _).mul
          (((measurable_gCorrUnitU X).comp (measurable_abs_sub_t t1)).pow_const _)
      refine MeasureTheory.Integrable.of_bound hm3.aestronglyMeasurable
        (L ^ ((3 * m - 3) / 2) * L ^ (m / 2)) (Filter.Eventually.of_forall fun t2 => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (gCorrUnitU_pos hX).le _)
        (Real.rpow_nonneg (gCorrUnitU_pos hX).le _))]
      exact mul_le_mul
        (Real.rpow_le_rpow (gCorrUnitU_pos hX).le (gCorrUnitU_le_log hX) (by linarith))
        (Real.rpow_le_rpow (gCorrUnitU_pos hX).le (gCorrUnitU_le_log hX) (by linarith))
        (Real.rpow_nonneg (gCorrUnitU_pos hX).le _) (Real.rpow_nonneg hLpos.le _)
    exact (((h1'.add h2').add h3).add h4').const_mul K0
  have hint_t1_t2_bound : ∀ t0 ∈ s,
      (∫ t1 in s, ∫ t2 in s,
        ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) ≤
      K0 * (16 * I1 * I2) := by
    intro t0 ht0
    have hint_lhs_t2 : ∀ t1 : ℝ, MeasureTheory.IntegrableOn
        (fun t2 => ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) s :=
      fun t1 => MeasureTheory.integrable_finsetSum _ fun d0 hd0 => (hf_int d0 hd0).const_mul _
    have hint_lhs_t1 : MeasureTheory.IntegrableOn
        (fun t1 => ∫ t2 in s, ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) s := by
      have hrew : (fun t1 => ∫ t2 in s,
          ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
          fun t1 => ∑ d0 ∈ classSupport X,
            (‖L8 d0 t0‖ ^ (2 * m - 2) * ∫ t2 in s, ‖L8 d0 t2‖) * ‖L8 d0 t1‖ := by
        ext t1
        rw [MeasureTheory.integral_finsetSum _ fun d0 hd0 => (hf_int d0 hd0).const_mul _]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        rw [MeasureTheory.integral_const_mul]; ring
      rw [hrew]
      exact MeasureTheory.integrable_finsetSum _ fun d0 hd0 => (hf_int d0 hd0).const_mul _
    have hstep2 : ∀ t1 ∈ s,
        (∫ t2 in s, ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) ≤
        K0 * ((gCorrUnitU X |t0 - t1|) ^ (m / 2) * (2 * I2) +
              (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (2 * I1) +
              (∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) +
              (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (2 * I1)) := by
      intro t1 ht1
      have hmono := MeasureTheory.setIntegral_mono_on (hint_lhs_t2 t1) (hint_G_t2 t0 t1)
        measurableSet_Icc (hpt t0 ht0 t1 ht1)
      rw [MeasureTheory.integral_const_mul] at hmono
      refine hmono.trans (mul_le_mul_of_nonneg_left ?_ hK0_nn)
      have h1' : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2)) s :=
        (integrableOn_gCorrUnitU_rpow' (X := X) (a := t0) (α := (3 * m - 3) / 2)
          (c := Δ) (d := 2 * Δ) hX (by linarith)).const_mul _
      have h2' : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t0 - t2|) ^ (m / 2)) s :=
        (integrableOn_gCorrUnitU_rpow' (X := X) (a := t0) (α := m / 2)
          (c := Δ) (d := 2 * Δ) hX (by linarith)).const_mul _
      have h4' : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) s :=
        (integrableOn_gCorrUnitU_rpow' (X := X) (a := t1) (α := m / 2)
          (c := Δ) (d := 2 * Δ) hX (by linarith)).const_mul _
      have h3' : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) s := by
        have hm3 : Measurable (fun t2 : ℝ =>
            (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) :=
          (((measurable_gCorrUnitU X).comp (measurable_abs_sub_t t0)).pow_const _).mul
            (((measurable_gCorrUnitU X).comp (measurable_abs_sub_t t1)).pow_const _)
        refine MeasureTheory.Integrable.of_bound hm3.aestronglyMeasurable
          (L ^ ((3 * m - 3) / 2) * L ^ (m / 2)) (Filter.Eventually.of_forall fun t2 => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (gCorrUnitU_pos hX).le _)
          (Real.rpow_nonneg (gCorrUnitU_pos hX).le _))]
        exact mul_le_mul
          (Real.rpow_le_rpow (gCorrUnitU_pos hX).le (gCorrUnitU_le_log hX) (by linarith))
          (Real.rpow_le_rpow (gCorrUnitU_pos hX).le (gCorrUnitU_le_log hX) (by linarith))
          (Real.rpow_nonneg (gCorrUnitU_pos hX).le _) (Real.rpow_nonneg hLpos.le _)
      have h12' : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) +
            (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t0 - t2|) ^ (m / 2)) s :=
        h1'.add h2'
      have h123' : MeasureTheory.IntegrableOn
          (fun t2 => (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) +
            (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t0 - t2|) ^ (m / 2) +
            (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) s :=
        h12'.add h3'
      dsimp only [G]
      rw [MeasureTheory.integral_add h123' h4',
        MeasureTheory.integral_add h12' h3', MeasureTheory.integral_add h1' h2',
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have ha2 : (∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2)) ≤ 2 * I2 := by
        simpa [abs_sub_comm] using integral_shifted_gCorrUnitU_shell hX hΔpos ht0 (by linarith : 0 ≤ (3 * m - 3) / 2)
      have ha1 : (∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ (m / 2)) ≤ 2 * I1 := by
        simpa [abs_sub_comm] using integral_shifted_gCorrUnitU_shell hX hΔpos ht0 (by linarith : 0 ≤ m / 2)
      have hb1 : (∫ t2 in s, (gCorrUnitU X |t1 - t2|) ^ (m / 2)) ≤ 2 * I1 := by
        simpa [abs_sub_comm] using integral_shifted_gCorrUnitU_shell hX hΔpos ht1 (by linarith : 0 ≤ m / 2)
      have hnn1 : 0 ≤ (gCorrUnitU X |t0 - t1|) ^ (m / 2) :=
        Real.rpow_nonneg (gCorrUnitU_pos hX).le _
      have hnn2 : 0 ≤ (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) :=
        Real.rpow_nonneg (gCorrUnitU_pos hX).le _
      linarith [mul_le_mul_of_nonneg_left ha2 hnn1,
        mul_le_mul_of_nonneg_left ha1 hnn2, mul_le_mul_of_nonneg_left hb1 hnn2]
    have hprod_int : MeasureTheory.Integrable
        (Function.uncurry fun t1 t2 : ℝ =>
          (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2))
        ((MeasureTheory.volume.restrict s).prod (MeasureTheory.volume.restrict s)) := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          (gCorrUnitU X |t0 - p.2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |p.1 - p.2|) ^ (m / 2)) :=
        (((measurable_gCorrUnitU X).comp (measurable_abs_const_sub_snd t0)).pow_const _).mul
          (((measurable_gCorrUnitU X).comp measurable_abs_fst_sub_snd).pow_const _)
      refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable
        (L ^ ((3 * m - 3) / 2) * L ^ (m / 2))
        (Filter.Eventually.of_forall fun ⟨p1, p2⟩ => ?_)
      show ‖(gCorrUnitU X |t0 - p2|) ^ ((3 * m - 3) / 2) *
        (gCorrUnitU X |p1 - p2|) ^ (m / 2)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (gCorrUnitU_pos hX).le _)
        (Real.rpow_nonneg (gCorrUnitU_pos hX).le _))]
      exact mul_le_mul
        (Real.rpow_le_rpow (gCorrUnitU_pos hX).le (gCorrUnitU_le_log hX) (by linarith))
        (Real.rpow_le_rpow (gCorrUnitU_pos hX).le (gCorrUnitU_le_log hX) (by linarith))
        (Real.rpow_nonneg (gCorrUnitU_pos hX).le _) (Real.rpow_nonneg hLpos.le _)
    have hint_t3 : MeasureTheory.IntegrableOn
        (fun t1 => ∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) s :=
      hprod_int.integral_prod_left
    have hint_t1_1 : MeasureTheory.IntegrableOn
        (fun t1 => (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (2 * I2)) s :=
      (integrableOn_gCorrUnitU_rpow' (X := X) (a := t0) (α := m / 2)
        (c := Δ) (d := 2 * Δ) hX (by linarith)).mul_const _
    have hint_t1_2 : MeasureTheory.IntegrableOn
        (fun t1 => (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (2 * I1)) s :=
      (integrableOn_gCorrUnitU_rpow' (X := X) (a := t0) (α := (3 * m - 3) / 2)
        (c := Δ) (d := 2 * Δ) hX (by linarith)).mul_const _
    have hAB : MeasureTheory.IntegrableOn
        (fun t1 => (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (2 * I2) +
          (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (2 * I1)) s :=
      hint_t1_1.add hint_t1_2
    have hABC : MeasureTheory.IntegrableOn
        (fun t1 => (gCorrUnitU X |t0 - t1|) ^ (m / 2) * (2 * I2) +
          (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2) * (2 * I1) +
          (∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) *
            (gCorrUnitU X |t1 - t2|) ^ (m / 2))) s :=
      hAB.add hint_t3
    have hmono1 := MeasureTheory.setIntegral_mono_on hint_lhs_t1
      ((((hint_t1_1.add hint_t1_2).add hint_t3).add hint_t1_2).const_mul K0) measurableSet_Icc hstep2
    rw [MeasureTheory.integral_const_mul] at hmono1
    simp only [Pi.add_apply] at hmono1
    rw [MeasureTheory.integral_add hABC hint_t1_2,
      MeasureTheory.integral_add hAB hint_t3,
      MeasureTheory.integral_add hint_t1_1 hint_t1_2,
      MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const] at hmono1
    have hswap3 :
        (∫ t1 in s, ∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2))
        ≤ 4 * I1 * I2 := by
      rw [MeasureTheory.integral_integral_swap hprod_int]
      have hinner : ∀ t2 ∈ s,
          (∫ t1 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2)) ≤
          (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (2 * I1) := by
        intro t2 ht2
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_shifted_gCorrUnitU_shell hX hΔpos ht2 (by linarith : 0 ≤ m / 2))
          (Real.rpow_nonneg (gCorrUnitU_pos hX).le _)
      have hmono3 := MeasureTheory.setIntegral_mono_on hprod_int.integral_prod_right hint_t1_2
        measurableSet_Icc hinner
      rw [MeasureTheory.integral_mul_const] at hmono3
      have ha2 : (∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2)) ≤ 2 * I2 := by
        simpa [abs_sub_comm] using
          integral_shifted_gCorrUnitU_shell hX hΔpos ht0 (by linarith : 0 ≤ (3 * m - 3) / 2)
      calc (∫ t2 in s, ∫ t1 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2) * (gCorrUnitU X |t1 - t2|) ^ (m / 2))
          ≤ (∫ t2 in s, (gCorrUnitU X |t0 - t2|) ^ ((3 * m - 3) / 2)) * (2 * I1) := hmono3
        _ ≤ (2 * I2) * (2 * I1) := mul_le_mul_of_nonneg_right ha2 (by positivity)
        _ = 4 * I1 * I2 := by ring
    have ha1 : (∫ t1 in s, (gCorrUnitU X |t0 - t1|) ^ (m / 2)) ≤ 2 * I1 := by
      simpa [abs_sub_comm] using integral_shifted_gCorrUnitU_shell hX hΔpos ht0 (by linarith : 0 ≤ m / 2)
    have ha2 : (∫ t1 in s, (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2)) ≤ 2 * I2 := by
      simpa [abs_sub_comm] using
        integral_shifted_gCorrUnitU_shell hX hΔpos ht0 (by linarith : 0 ≤ (3 * m - 3) / 2)
    refine hmono1.trans (mul_le_mul_of_nonneg_left ?_ hK0_nn)
    have hp1 : (∫ t1 in s, (gCorrUnitU X |t0 - t1|) ^ (m / 2)) * (2 * I2) ≤ 4 * I1 * I2 := by
      calc (∫ t1 in s, (gCorrUnitU X |t0 - t1|) ^ (m / 2)) * (2 * I2)
          ≤ (2 * I1) * (2 * I2) := mul_le_mul_of_nonneg_right ha1 (by positivity)
        _ = 4 * I1 * I2 := by ring
    have hp2 : (∫ t1 in s, (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2)) * (2 * I1) ≤ 4 * I1 * I2 := by
      calc (∫ t1 in s, (gCorrUnitU X |t0 - t1|) ^ ((3 * m - 3) / 2)) * (2 * I1)
          ≤ (2 * I2) * (2 * I1) := mul_le_mul_of_nonneg_right ha2 (by positivity)
        _ = 4 * I1 * I2 := by ring
    linarith
  have hint_t0_lhs : MeasureTheory.IntegrableOn
      (fun t0 => ∫ t1 in s, ∫ t2 in s,
        ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) s := by
    have hrew : (fun t0 => ∫ t1 in s, ∫ t2 in s,
        ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
        fun t0 => ∑ d0 ∈ classSupport X,
          ((∫ t1 in s, ‖L8 d0 t1‖) * (∫ t2 in s, ‖L8 d0 t2‖)) * ‖L8 d0 t0‖ ^ (2 * m - 2) := by
      ext t0
      have h1_rew : (fun t1 => ∫ t2 in s,
          ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) =
          fun t1 => ∑ d0 ∈ classSupport X,
            (‖L8 d0 t0‖ ^ (2 * m - 2) * ∫ t2 in s, ‖L8 d0 t2‖) * ‖L8 d0 t1‖ := by
        ext t1
        rw [MeasureTheory.integral_finsetSum _ fun d0 hd0 => (hf_int d0 hd0).const_mul _]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        rw [MeasureTheory.integral_const_mul]; ring
      rw [h1_rew, MeasureTheory.integral_finsetSum _ fun d0 hd0 => (hf_int d0 hd0).const_mul _]
      refine Finset.sum_congr rfl fun d0 _ => ?_
      rw [MeasureTheory.integral_const_mul]; ring
    rw [hrew]
    exact MeasureTheory.integrable_finsetSum _ fun d0 hd0 => (hfp_int d0 hd0).const_mul _
  have hstep_t0 :
      (∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
        ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) ≤
      Δ * (K0 * (16 * I1 * I2)) := by
    have hmono := MeasureTheory.setIntegral_mono_on hint_t0_lhs
      (continuousOn_const.integrableOn_Icc (a := Δ) (b := 2 * Δ)) measurableSet_Icc hint_t1_t2_bound
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const, smul_eq_mul, show 2 * Δ - Δ = Δ by ring]
  have hΔ_all : Δ ^ (2 * m - 3) * (Δ * Δ ^ (-(m ^ 2 + m))) = Δ ^ (m - m ^ 2 - 2) := by
    conv_lhs => rw [show Δ * Δ ^ (-(m ^ 2 + m)) = Δ ^ (1 : ℝ) * Δ ^ (-(m ^ 2 + m)) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hΔpos, ← Real.rpow_add hΔpos]; congr 1; ring
  have hcol := hcollapse X Δ hX hΔL hΔ1
  dsimp only at hcol
  calc (∑ d0 ∈ classSupport X, (∫ t in s, ‖L8 d0 t‖) ^ (2 * m))
      ≤ ∑ d0 ∈ classSupport X, (Δ ^ (2 * m - 3) * ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
          ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖) := Finset.sum_le_sum hsingle
    _ = Δ ^ (2 * m - 3) * ∫ t0 in s, ∫ t1 in s, ∫ t2 in s,
          ∑ d0 ∈ classSupport X, ‖L8 d0 t0‖ ^ (2 * m - 2) * ‖L8 d0 t1‖ * ‖L8 d0 t2‖ := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ Δ ^ (2 * m - 3) * (Δ * (K0 * (16 * I1 * I2))) :=
        mul_le_mul_of_nonneg_left hstep_t0 (Real.rpow_nonneg hΔpos.le _)
    _ = 16 * C0 * X * (L ^ ((m - 1) ^ 2 + 1 / 2) *
          (Δ ^ (2 * m - 3) * (Δ * Δ ^ (-(m ^ 2 + m)))) * (I1 * I2)) := by
        dsimp only [K0]; ring
    _ = 16 * C0 * X * (L ^ ((m - 1) ^ 2 + 1 / 2) * Δ ^ (m - m ^ 2 - 2) * (I1 * I2)) := by
        rw [hΔ_all]
    _ ≤ 16 * C0 * X * (Cshell * (2 * Δ * L) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m + 1)) :=
        mul_le_mul_of_nonneg_left hcol (by positivity)
    _ = 16 * C0 * Cshell * X * (2 * Δ * L) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m + 1) := by ring

/-- **Théorème principal : `UnitIntervalMomentBound` (zéro `sorry`)** — ferme l'intervalle `[0, 1]`
pour tout `m > (1 + √5)/2` et `3 ≤ X` à partir de `ShiftedMoment1CoreBound`,
`ShiftedMoments3UnitBound` et du relèvement `‖classLHalf‖ ≤ 4 * ‖L8‖`. -/
theorem unit_interval_moment_k2_of_harper
    {classSupport : ℝ → Finset ℕ} {classLHalf L8 : ℕ → ℝ → ℂ} {m : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m)
    (hcore1 : ShiftedMoment1CoreBound classSupport L8 m)
    (hshift3 : ShiftedMoments3UnitBound classSupport L8 m)
    (hlift : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ t : ℝ, ‖classLHalf d0 t‖ ≤ 4 * ‖L8 d0 t‖)
    (hcont : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, Continuous (fun t => ‖L8 d0 t‖)) :
    ∃ C > 0, ∀ X : ℝ, 3 ≤ X →
      (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖) ^ (2 * m)) ≤
        C * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
  have hm32 : (3 : ℝ) / 2 < m := by
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨C1, hC1, h1pt⟩ := hcore1
  obtain ⟨Csh, hCsh, hshell⟩ := shell_moment_k2_le hm hshift3 hcont
  set q : ℝ := (2 : ℝ) ^ (-(1 / (2 * m - 1)))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := by
    dsimp only [q]
    have hexp : -(1 / (2 * m - 1)) < 0 := neg_lt_zero.mpr (div_pos one_pos (by linarith))
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  set Cw : ℝ := (1 / (1 - q)) ^ (2 * m - 1)
  have hCw_pos : 0 < Cw := Real.rpow_pos_of_pos (div_pos one_pos (sub_pos.mpr hq1)) _
  refine ⟨4 ^ (2 * m) * 2 ^ (2 * m) * (C1 + Cw * Csh * 2), by positivity, fun X hX => ?_⟩
  set L : ℝ := Real.log X
  have hL1 : 1 < L := log_gt_one_U hX
  have hLpos : 0 < L := by linarith
  have hlift_sum :
      (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖) ^ (2 * m)) ≤
      4 ^ (2 * m) * ∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) 1, ‖L8 d0 t‖) ^ (2 * m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d0 hd0 => ?_
    by_cases hint_cl : MeasureTheory.IntegrableOn (fun t => ‖classLHalf d0 t‖) (Set.Icc 0 1)
    · have hint_8 : MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖) (Set.Icc 0 1) :=
        (hcont X hX d0 hd0).continuousOn.integrableOn_Icc
      have hle : (∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖) ≤
          4 * ∫ t in Set.Icc (0 : ℝ) 1, ‖L8 d0 t‖ := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_mono_on hint_cl (hint_8.const_mul 4) measurableSet_Icc
          fun t _ => hlift X hX d0 hd0 t
      calc (∫ t in Set.Icc (0 : ℝ) 1, ‖classLHalf d0 t‖) ^ (2 * m)
          ≤ (4 * ∫ t in Set.Icc (0 : ℝ) 1, ‖L8 d0 t‖) ^ (2 * m) :=
            Real.rpow_le_rpow
              (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
              hle (by linarith)
        _ = 4 ^ (2 * m) * (∫ t in Set.Icc (0 : ℝ) 1, ‖L8 d0 t‖) ^ (2 * m) :=
            Real.mul_rpow (by norm_num)
              (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
    · rw [MeasureTheory.integral_undef hint_cl, Real.zero_rpow (by linarith)]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) _)
  set nL : ℕ := ⌊2 * L⌋₊
  have hnL2 : 2 ≤ nL := Nat.le_floor (by push_cast; linarith)
  have hnL0 : nL ≠ 0 := by omega
  set K : ℕ := Nat.log2 nL
  have hK1 : 1 ≤ K := (Nat.le_log2 hnL0).mpr (by simpa using hnL2)
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * L := by
    have hnat : 2 ^ K ≤ nL := (Nat.le_log2 hnL0).mp le_rfl
    exact (by exact_mod_cast hnat : (2 : ℝ) ^ K ≤ (nL : ℝ)).trans (Nat.floor_le (by linarith))
  have hL_lt_2K : L < (2 : ℝ) ^ K := by
    have hnat : nL < 2 ^ (K + 1) := (Nat.log2_lt hnL0).mp (Nat.lt_succ_self K)
    have hR : (nL : ℝ) + 1 ≤ (2 ^ (K + 1) : ℕ) := by exact_mod_cast (by omega : nL + 1 ≤ 2 ^ (K + 1))
    have hfl := Nat.lt_floor_add_one (2 * L)
    push_cast at hR
    rw [pow_succ] at hR
    linarith
  set Δ0 : ℝ := 1 / (2 : ℝ) ^ K
  have hΔ0_pos : 0 < Δ0 := by positivity
  have hΔ0_le : Δ0 ≤ 1 / L := by
    dsimp only [Δ0]; rw [one_div, one_div]; exact inv_anti₀ hLpos hL_lt_2K.le
  -- Borne de la boîte centrale [0, Δ0]
  have hcore_sum :
      (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m)) ≤
      C1 * X * L ^ (2 * m ^ 2 - m + 1) := by
    have hsingle : ∀ d0 ∈ classSupport X,
        (∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m) ≤
        Δ0 ^ (2 * m - 1) * ∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖ ^ (2 * m) := fun d0 hd0 => by
      have hjen := rpow_integral_Icc_le hΔ0_pos (by linarith : 1 ≤ 2 * m)
        (fun _ _ => norm_nonneg _) (hcont X hX d0 hd0).continuousOn.integrableOn_Icc
        (((hcont X hX d0 hd0).rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_Icc)
      simpa only [sub_zero] using hjen
    have hint_2m : ∀ d0 ∈ classSupport X,
        MeasureTheory.IntegrableOn (fun t => ‖L8 d0 t‖ ^ (2 * m)) (Set.Icc 0 Δ0) := fun d0 hd0 =>
      ((hcont X hX d0 hd0).rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_Icc
    have hmono : (∫ t in Set.Icc (0 : ℝ) Δ0, ∑ d0 ∈ classSupport X, ‖L8 d0 t‖ ^ (2 * m)) ≤
        Δ0 * (C1 * X * L ^ (2 * m ^ 2 + m)) := by
      have h1 := MeasureTheory.setIntegral_mono_on (MeasureTheory.integrable_finsetSum _ hint_2m)
        (continuousOn_const.integrableOn_Icc (a := (0 : ℝ)) (b := Δ0)) measurableSet_Icc
        fun t ht => h1pt X hX t ht.1 (ht.2.trans hΔ0_le)
      refine h1.trans_eq ?_
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hΔ0_pos.le,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hΔ0_pow : Δ0 ^ (2 * m - 1) * Δ0 ≤ L ^ (-(2 * m)) := by
      have h1 : Δ0 ^ (2 * m - 1) * Δ0 = Δ0 ^ (2 * m) := by
        conv_lhs => rhs; rw [← Real.rpow_one Δ0]
        rw [← Real.rpow_add hΔ0_pos]; congr 1; ring
      rw [h1]
      calc Δ0 ^ (2 * m) ≤ (1 / L) ^ (2 * m) := Real.rpow_le_rpow hΔ0_pos.le hΔ0_le (by linarith)
        _ = L ^ (-(2 * m)) := by rw [one_div, Real.inv_rpow hLpos.le, Real.rpow_neg hLpos.le]
    have hL_comb : L ^ (-(2 * m)) * L ^ (2 * m ^ 2 + m) ≤ L ^ (2 * m ^ 2 - m + 1) := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc (∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m))
        ≤ ∑ d0 ∈ classSupport X, (Δ0 ^ (2 * m - 1) * ∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖ ^ (2 * m)) :=
          Finset.sum_le_sum hsingle
      _ = Δ0 ^ (2 * m - 1) * ∫ t in Set.Icc (0 : ℝ) Δ0, ∑ d0 ∈ classSupport X, ‖L8 d0 t‖ ^ (2 * m) := by
          rw [← Finset.mul_sum, MeasureTheory.integral_finsetSum _ hint_2m]
      _ ≤ Δ0 ^ (2 * m - 1) * (Δ0 * (C1 * X * L ^ (2 * m ^ 2 + m))) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hΔ0_pos.le _)
      _ = C1 * X * ((Δ0 ^ (2 * m - 1) * Δ0) * L ^ (2 * m ^ 2 + m)) := by ring
      _ ≤ C1 * X * (L ^ (-(2 * m)) * L ^ (2 * m ^ 2 + m)) := by gcongr
      _ ≤ C1 * X * L ^ (2 * m ^ 2 - m + 1) := mul_le_mul_of_nonneg_left hL_comb (by positivity)
  -- Borne des coquilles dyadiques r = 1 .. K
  let Δ : ℕ → ℝ := fun r => 1 / (2 : ℝ) ^ r
  let u : ℕ → ℝ := fun r => 2 * Δ r * L
  let wr : ℕ → ℝ := fun r => (u r) ^ (-(1 / (2 * m - 1)))
  have hu_ge : ∀ r ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - r) ≤ u r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hpow_eq : (2 : ℝ) ^ K = (2 : ℝ) ^ r * (2 : ℝ) ^ (K - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr.2]
    dsimp only [u, Δ]
    rw [show 2 * (1 / (2 : ℝ) ^ r) * L = (2 * L) / (2 : ℝ) ^ r by ring,
      le_div_iff₀ (by positivity)]
    linarith [hpow_eq]
  have hu_pos : ∀ r ∈ Finset.Icc 1 K, 0 < u r := fun r _ => by dsimp only [u, Δ]; positivity
  have hwr_pos : ∀ r ∈ Finset.Icc 1 K, 0 < wr r := fun r hr => Real.rpow_pos_of_pos (hu_pos r hr) _
  have hW_pos : 0 < ∑ r ∈ Finset.Icc 1 K, wr r :=
    Finset.sum_pos hwr_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩⟩
  have hW_le : (∑ r ∈ Finset.Icc 1 K, wr r) ≤ 1 / (1 - q) := by
    have hterm : ∀ r ∈ Finset.Icc 1 K, wr r ≤ q ^ (K - r) := by
      intro r hr
      dsimp only [wr, q]
      calc (u r) ^ (-(1 / (2 * m - 1)))
          ≤ ((2 : ℝ) ^ (K - r)) ^ (-(1 / (2 * m - 1))) := by
            rw [Real.rpow_neg (hu_pos r hr).le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by positivity) (hu_ge r hr)
                (by
                  have h2m : (0 : ℝ) < 2 * m - 1 := by linarith
                  positivity))
        _ = ((2 : ℝ) ^ ((K - r : ℕ) : ℝ)) ^ (-(1 / (2 * m - 1))) := by rw [Real.rpow_natCast]
        _ = ((2 : ℝ) ^ (-(1 / (2 * m - 1)))) ^ ((K - r : ℕ) : ℝ) := by
            rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
        _ = ((2 : ℝ) ^ (-(1 / (2 * m - 1)))) ^ (K - r) := Real.rpow_natCast _ _
    have hbij : (∑ r ∈ Finset.Icc 1 K, q ^ (K - r)) = ∑ s ∈ Finset.range K, q ^ s := by
      refine Finset.sum_bij (fun r _ => K - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
      · intro s hs; simp only [Finset.mem_range] at hs
        exact ⟨K - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    exact (Finset.sum_le_sum hterm).trans (hbij.le.trans (geom_sum_le_inv_one_sub hq0 hq1 K))
  have hinv_u_sum : (∑ r ∈ Finset.Icc 1 K, (u r) ^ (-(1 : ℝ))) ≤ 2 := by
    have hterm : ∀ r ∈ Finset.Icc 1 K, (u r) ^ (-(1 : ℝ)) ≤ ((1 : ℝ) / 2) ^ (K - r) := by
      intro r hr
      rw [Real.rpow_neg_one, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (hu_ge r hr)
    have hbij : (∑ r ∈ Finset.Icc 1 K, ((1 : ℝ) / 2) ^ (K - r)) =
        ∑ s ∈ Finset.range K, ((1 : ℝ) / 2) ^ s := by
      refine Finset.sum_bij (fun r _ => K - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
      · intro s hs; simp only [Finset.mem_range] at hs
        exact ⟨K - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hgeom := geom_sum_le_inv_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) K
    norm_num at hgeom
    exact (Finset.sum_le_sum hterm).trans (hbij.le.trans hgeom)
  have hshells_sum :
      (∑ d0 ∈ classSupport X,
        (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)) ≤
      Cw * Csh * 2 * X * L ^ (2 * m ^ 2 - m + 1) := by
    have hdisc : ∀ d0 ∈ classSupport X,
        (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m) ≤
        Cw * ∑ r ∈ Finset.Icc 1 K,
          u r * (∫ t in Set.Icc (Δ r) (2 * Δ r), ‖L8 d0 t‖) ^ (2 * m) := by
      intro d0 _
      have h1 := rpow_finset_sum_weighted_le (S := Finset.Icc 1 K)
        (a := fun r => ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖)
        (w := wr) (p := 2 * m) (by linarith)
        (fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
        hwr_pos hW_pos
      have hWpow : (∑ r ∈ Finset.Icc 1 K, wr r) ^ (2 * m - 1) ≤ Cw :=
        Real.rpow_le_rpow hW_pos.le hW_le (by linarith)
      have hsum_eq :
          (∑ r ∈ Finset.Icc 1 K,
            ((∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) / wr r) ^ (2 * m) * wr r) =
          ∑ r ∈ Finset.Icc 1 K, u r * (∫ t in Set.Icc (Δ r) (2 * Δ r), ‖L8 d0 t‖) ^ (2 * m) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have h2Δ : (1 : ℝ) / (2 : ℝ) ^ (r - 1) = 2 * Δ r := by
          dsimp only [Δ]
          have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) (r - 1)).ne']
        rw [h2Δ, Real.div_rpow
          (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
          (hwr_pos r hr).le]
        have hwr_pow : wr r / (wr r) ^ (2 * m) = u r := by
          have hpos := hwr_pos r hr
          have h1 := Real.rpow_sub hpos (1 : ℝ) (2 * m)
          rw [Real.rpow_one] at h1
          rw [← h1]
          have hexp : (1 : ℝ) - 2 * m = -(2 * m - 1) := by ring
          rw [hexp]
          dsimp only [wr]
          rw [← Real.rpow_mul (hu_pos r hr).le, neg_mul_neg, one_div,
            inv_mul_cancel₀ (ne_of_gt (by linarith : (0 : ℝ) < 2 * m - 1)), Real.rpow_one]
        calc (∫ t in Set.Icc (Δ r) (2 * Δ r), ‖L8 d0 t‖) ^ (2 * m) / (wr r) ^ (2 * m) * wr r
            = (wr r / (wr r) ^ (2 * m)) * (∫ t in Set.Icc (Δ r) (2 * Δ r), ‖L8 d0 t‖) ^ (2 * m) := by ring
          _ = u r * (∫ t in Set.Icc (Δ r) (2 * Δ r), ‖L8 d0 t‖) ^ (2 * m) := by rw [hwr_pow]
      rw [hsum_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hWpow
        (Finset.sum_nonneg fun r hr => mul_nonneg (hu_pos r hr).le
          (Real.rpow_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) _)))
    calc (∑ d0 ∈ classSupport X,
            (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m))
        ≤ ∑ d0 ∈ classSupport X,
            (Cw * ∑ r ∈ Finset.Icc 1 K, u r * (∫ t in Set.Icc (Δ r) (2 * Δ r), ‖L8 d0 t‖) ^ (2 * m)) :=
          Finset.sum_le_sum hdisc
      _ = Cw * ∑ r ∈ Finset.Icc 1 K,
            u r * ∑ d0 ∈ classSupport X, (∫ t in Set.Icc (Δ r) (2 * Δ r), ‖L8 d0 t‖) ^ (2 * m) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ ≤ Cw * ∑ r ∈ Finset.Icc 1 K,
            u r * (Csh * X * (u r) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m + 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) hCw_pos.le
          simp only [Finset.mem_Icc] at hr
          have hΔr_L : 1 / (2 * L) ≤ Δ r := by
            dsimp only [Δ]; rw [one_div, one_div]
            have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ K :=
              pow_le_pow_right₀ (by norm_num) hr.2
            exact inv_anti₀ (by positivity) (h2r.trans h2K_le)
          have hΔr_half : Δ r ≤ 1 / 2 := by
            dsimp only [Δ]; rw [one_div, one_div]
            have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
              simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr.1
            exact inv_anti₀ (by norm_num) h2r
          exact mul_le_mul_of_nonneg_left (hshell X (Δ r) hX hΔr_L hΔr_half)
            (hu_pos r (Finset.mem_Icc.mpr hr)).le
      _ = Cw * (Csh * X * L ^ (2 * m ^ 2 - m + 1)) * ∑ r ∈ Finset.Icc 1 K, (u r) ^ (-(1 : ℝ)) := by
          have hrew : ∀ r ∈ Finset.Icc 1 K,
              u r * (Csh * X * (u r) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m + 1)) =
              (Csh * X * L ^ (2 * m ^ 2 - m + 1)) * (u r) ^ (-(1 : ℝ)) := by
            intro r hr
            have hu12 : u r * (u r) ^ (-(2 : ℝ)) = (u r) ^ (-(1 : ℝ)) := by
              conv_lhs => lhs; rw [← Real.rpow_one (u r)]
              rw [← Real.rpow_add (hu_pos r hr)]; norm_num
            calc u r * (Csh * X * (u r) ^ (-(2 : ℝ)) * L ^ (2 * m ^ 2 - m + 1))
                = (Csh * X * L ^ (2 * m ^ 2 - m + 1)) * (u r * (u r) ^ (-(2 : ℝ))) := by ring
              _ = (Csh * X * L ^ (2 * m ^ 2 - m + 1)) * (u r) ^ (-(1 : ℝ)) := by rw [hu12]
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]; ring
      _ ≤ Cw * (Csh * X * L ^ (2 * m ^ 2 - m + 1)) * 2 :=
          mul_le_mul_of_nonneg_left hinv_u_sum (by positivity)
      _ = Cw * Csh * 2 * X * L ^ (2 * m ^ 2 - m + 1) := by ring
  -- Combinaison finale boîte centrale + coquilles dyadiques
  have hdecomp : ∀ d0 ∈ classSupport X,
      (∫ t in Set.Icc (0 : ℝ) 1, ‖L8 d0 t‖) ^ (2 * m) ≤
      2 ^ (2 * m) * ((∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m) +
        (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)) := by
    intro d0 hd0
    rw [integral_Icc_zero_one_eq_core_add_shells (hcont X hX d0 hd0) K]
    have ha : 0 ≤ ∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    have hb : 0 ≤ ∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖ :=
      Finset.sum_nonneg fun _ _ =>
        MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    rcases le_total (∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖)
        (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) with h | h
    · calc ((∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) +
            ∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)
          ≤ (2 * ∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m) :=
            Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by linarith)
        _ = 2 ^ (2 * m) * (∑ r ∈ Finset.Icc 1 K,
              ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m) :=
            Real.mul_rpow (by norm_num) hb
        _ ≤ 2 ^ (2 * m) * ((∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m) +
              (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
              (Real.rpow_nonneg (by norm_num) _)
    · calc ((∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) +
            ∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)
          ≤ (2 * ∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m) :=
            Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by linarith)
        _ = 2 ^ (2 * m) * (∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m) :=
            Real.mul_rpow (by norm_num) ha
        _ ≤ 2 ^ (2 * m) * ((∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m) +
              (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _))
              (Real.rpow_nonneg (by norm_num) _)
  refine hlift_sum.trans ?_
  calc 4 ^ (2 * m) * ∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) 1, ‖L8 d0 t‖) ^ (2 * m)
      ≤ 4 ^ (2 * m) * ∑ d0 ∈ classSupport X,
          2 ^ (2 * m) * ((∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m) +
            (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdecomp) (by positivity)
    _ = 4 ^ (2 * m) * 2 ^ (2 * m) *
          ((∑ d0 ∈ classSupport X, (∫ t in Set.Icc (0 : ℝ) Δ0, ‖L8 d0 t‖) ^ (2 * m)) +
           ∑ d0 ∈ classSupport X,
            (∑ r ∈ Finset.Icc 1 K, ∫ t in Set.Icc (Δ r) (1 / (2 : ℝ) ^ (r - 1)), ‖L8 d0 t‖) ^ (2 * m)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ 4 ^ (2 * m) * 2 ^ (2 * m) *
          (C1 * X * L ^ (2 * m ^ 2 - m + 1) + Cw * Csh * 2 * X * L ^ (2 * m ^ 2 - m + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hcore_sum hshells_sum) (by positivity)
    _ = 4 ^ (2 * m) * 2 ^ (2 * m) * (C1 + Cw * Csh * 2) * X * L ^ (2 * m ^ 2 - m + 1) := by ring


/-! ## SECTION G : `GZMergeAtoms` — hypotheses litterature residuelles

Structure de l'interface restante (aucun `sorry` : ce sont des `Prop`
declarees ; instancier la structure = citer la reference). Convention
`L8 = classLHalf = classLHalfOf` (`L` au niveau naturel de la classe,
`σ = 1/2`) : `hlift` est alors `x ≤ 4·x` et la specialisation σ₀ = 1/2 du
parametre `σ₀` de `harper_loop_assembly` est la seule transition
(la borne specialisee est le contenu de `GZ Thm 1.1` a `σ = 1/2`). -/

/-- **Atomes de litterature de la borne mid-range Gao-Zhao** (6 champs) :
    les trois bornes `Shifted*` sont les specialisations a `σ = 1/2`,
    `shift = 2t`/`t₀,t₁,t₂`, de `GZMasterAtoms.harper_loop_assembly`
    (Gao-Zhao, Thm 1.1 — moments decales d'ordre `k = 2`) sur les L au
    niveau naturel des classes ; `perron_unsmoothed` est le vrai Perron
    tronque POINTWISE (Montgomery-Vaughan Thm 5.2 + GZ lemme 4.2 sur
    `X^{1/25} ≤ Y ≤ X` ; le moment `(4m-2)` est derive dans
    `perron_unsmoothed_moment`) ;
    `perron_smoothed` est la formule de Perron lissee tronquee a `t = X`
    (jointure `charSum ↔ ∫|L|/(1+t)`, noyau `|Φ̂| ≤ K/(1+t)` normalise) ;
    `edge_square` est `GzEdgeSquare.edge_square_right_edge` specialise a
    `ΦU` (HB95 sieve `hb95_cor2` + decomposition de Kronecker : F1/F2 via
    `ClassV2JacobiDecomp`, F3-F6 via le pli impair direct). -/
structure GZMergeAtoms where
  /-- `ShiftedMoment1CoreBound` au `σ = 1/2` (GZ Thm 1.1, boite centrale). -/
  shifted_core1 : DirichletLNonvanishingRightOfHalf →
    ∀ (j : Fin 6) (m : ℝ), (1 + Real.sqrt 5) / 2 < m →
      ShiftedMoment1CoreBound (classSupport j) (classLHalfOf j) m
  /-- `ShiftedMoments3UnitBound` au `σ = 1/2`, points `(2m-2, 1, 1)` sur
      `[0,1]` (GZ Thm 1.1). -/
  shifted_unit3 : DirichletLNonvanishingRightOfHalf →
    ∀ (j : Fin 6) (m : ℝ), (1 + Real.sqrt 5) / 2 < m →
      ShiftedMoments3UnitBound (classSupport j) (classLHalfOf j) m
  /-- `ShiftedMoments3TailBound` au `σ = 1/2` sur `[1, X]` (GZ Thm 1.1). -/
  shifted_tail3 : DirichletLNonvanishingRightOfHalf →
    ∀ (j : Fin 6) (m : ℝ), (1 + Real.sqrt 5) / 2 < m →
      ShiftedMoments3TailBound (classSupport j) (classLHalfOf j) m
  /-- Vrai Perron tronque POINTWISE (Montgomery-Vaughan Thm 5.2 + GZ lem 4.2) :
      sur `X^{1/25} ≤ Y ≤ X`, `‖∑_{n≤Y} χ(n)‖ ≤ K·√Y·(1 + ∫₀^X ‖L‖/(1+t))`
      (sous GRH ; le domaine `X^{1/25} ≤ Y` absorbe les segments horizontaux
      `(XY)^ε/√Y ≤ 1`). Le moment `(4m-2)` est DERIVE dans
      `perron_unsmoothed_moment` via le moteur integral-L a `m' = 2m-1`. -/
  perron_unsmoothed : DirichletLNonvanishingRightOfHalf →
    ∃ K : ℝ, 0 < K ∧ ∀ (j : Fin 6) (X Y : ℝ),
      3 ≤ X → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
      ∀ d₀ ∈ classSupport j X,
        ‖classWVal j d₀ Y‖ ≤
          K * Real.sqrt Y * (1 + ∫ t in Set.Icc (0 : ℝ) X,
            ‖classLHalfOf j d₀ t‖ / (1 + t))
  /-- Formule de Perron lissee SOUS GRH : `‖∑ χ(n) Φ(n/Y)‖ ≤ K·(1 + ∫₀^X ‖L‖/(1+t))`
      pointwise sur le support. Borne etendue a `Icc 0 X` : la queue de Mellin de
      `gzPhiU` (affine par morceaux, decroissance `O(X^{1/25}/t^2)`) n'est couverte
      qu'en tronquant a `E ≥ X^{1/25}` sur la sous-zone `10 ≤ Y ≪ X^{1/25}`
      (GZ §4 coupe a `E = max(Y, X^δ)` ; `Icc 0 X` l'absorbe uniformement). -/
  perron_smoothed : DirichletLNonvanishingRightOfHalf →
    ∃ K : ℝ, 0 < K ∧ ∀ (j : Fin 6) (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → Y ≤ X →
      ∀ d₀ ∈ classSupport j X,
        ‖classSVal j d₀ (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ≤
          K * (1 + ∫ t in Set.Icc (0 : ℝ) X,
            ‖classLHalfOf j d₀ t‖ / (1 + t))
  /-- `edge_square` grande plage (`X^{1/25} ≤ Y`) : borne HB95 sieve +
      decomposition Kronecker (`GzEdgeSquare.edge_square_right_edge`). -/
  edge_square : ∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : Fin 6) (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
        ∑ d₀ ∈ classSupport j X,
          ‖classEVal j d₀ (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ^ 2
        ≤ C1 * X ^ (49 / 50 : ℝ) * Y

/-! ## SECTION H : assemblages des champs `smoothed_moment` / `edge_moment` -/

/-- **Champ `smoothed_moment`** : jointure Perron lisse (`perron_smoothed`)
    + moteur `lem42_engine_k2_of_unit_and_harper` (alimente par
    `unit_interval_moment_k2_of_harper` sur `shifted_core1`/`shifted_unit3`
    et `tail_moment_k2_of_shifted3` sur `shifted_tail3`). -/
theorem smoothed_moment_field (A : GZMergeAtoms)
    (hGRH : DirichletLNonvanishingRightOfHalf) (j : Fin 6) {m : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → 10 ≤ Y → Y ≤ X →
      smoothedClassMoment j (gzPhiU (X ^ (1 / 25 : ℝ))) X Y m ≤
        C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm_pos : (0 : ℝ) < m := by linarith
  have h2m_nn : (0 : ℝ) ≤ 2 * m := by linarith
  have he_pos : (0 : ℝ) < 2 * m ^ 2 - m + 1 := by
    nlinarith [sq_nonneg (4 * m - 1), sq_nonneg (m - 1 / 4)]
  obtain ⟨K, hK, hperron⟩ := A.perron_smoothed hGRH
  have hlift : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport j X, ∀ t : ℝ,
      ‖classLHalfOf j d0 t‖ ≤ 4 * ‖classLHalfOf j d0 t‖ :=
    fun X _ d0 _ t => classLHalf_le_four_self j d0 t
  have hcont : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport j X,
      Continuous (fun t => ‖classLHalfOf j d0 t‖) :=
    fun X _ d0 hd0 => continuous_norm_classLHalfOf (classSupport_ne_zero hd0)
  obtain ⟨Clem, hClem, hlem⟩ := lem42_engine_k2_of_unit_and_harper hm
    (le_refl (2 * m ^ 2 - m + 1))
    (unit_interval_moment_k2_of_harper hm
      (A.shifted_core1 hGRH j m hm) (A.shifted_unit3 hGRH j m hm) hlift hcont)
    (A.shifted_tail3 hGRH j m hm) hlift hcont hcont
  refine ⟨(2 * K) ^ (2 * m) * (1 + Clem), by positivity, ?_⟩
  intro X Y hX hY hYX
  set Φ := gzPhiU (X ^ (1 / 25 : ℝ))
  have hXpos : (0 : ℝ) < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    have hXe : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_three hX
    linarith [Real.log_lt_log (Real.exp_pos 1) hXe, Real.log_exp 1]
  have hloge1 : (1 : ℝ) ≤ (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
    Real.one_le_rpow hlog1 (le_of_lt he_pos)
  have hY1 : (1 : ℝ) ≤ Y ^ m := by
    have h := Real.rpow_le_rpow (show (0:ℝ) ≤ (1:ℝ) by norm_num)
      (show (1:ℝ) ≤ Y by linarith) (le_of_lt hm_pos)
    rwa [Real.one_rpow] at h
  have hCK : (0 : ℝ) ≤ (2 * K) ^ (2 * m) := Real.rpow_nonneg (by linarith) _
  have hpt : ∀ d0 ∈ classSupport j X,
      ‖classSVal j d0 Φ Y‖ ^ (2 * m) ≤
        (2 * K) ^ (2 * m) *
          (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m)) := by
    intro d0 hd0
    have hI : (0 : ℝ) ≤
        ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc
        (fun t ht => div_nonneg (norm_nonneg _)
          (by have ht0 := (Set.mem_Icc.mp ht).1; linarith))
    have hbound := hperron j X Y hX hY hYX d0 hd0
    have h1 : ‖classSVal j d0 Φ Y‖ ^ (2 * m) ≤
        (K * (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t))) ^ (2 * m) :=
      Real.rpow_le_rpow (norm_nonneg _) hbound h2m_nn
    have h2 : (K * (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t))) ^ (2 * m) =
        K ^ (2 * m) * (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m) :=
      Real.mul_rpow (le_of_lt hK) (by linarith)
    have h3 : (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m) ≤
        2 ^ (2 * m) * (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m)) := by
      have h := add_rpow_le_two_rpow_mul_skeleton zero_le_one hI h2m_nn
      rwa [Real.one_rpow] at h
    calc ‖classSVal j d0 Φ Y‖ ^ (2 * m)
        ≤ (K * (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t))) ^ (2 * m) := h1
      _ = K ^ (2 * m) * (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m) := h2
      _ ≤ K ^ (2 * m) * (2 ^ (2 * m) *
            (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (le_of_lt hK) _)
      _ = (2 * K) ^ (2 * m) *
            (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m)) := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_of_lt hK)]; ring
  have hsum : (∑ d0 ∈ classSupport j X, ‖classSVal j d0 Φ Y‖ ^ (2 * m)) ≤
      (2 * K) ^ (2 * m) * (((classSupport j X).card : ℝ) +
        Clem * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)) := by
    calc (∑ d0 ∈ classSupport j X, ‖classSVal j d0 Φ Y‖ ^ (2 * m))
        ≤ ∑ d0 ∈ classSupport j X, (2 * K) ^ (2 * m) *
            (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m)) :=
          Finset.sum_le_sum hpt
      _ = (2 * K) ^ (2 * m) *
            ∑ d0 ∈ classSupport j X,
              (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * K) ^ (2 * m) * (((classSupport j X).card : ℝ) +
            ∑ d0 ∈ classSupport j X,
              (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (2 * m)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (2 * K) ^ (2 * m) * (((classSupport j X).card : ℝ) +
            Clem * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (hlem X X hX hXpos (le_refl X))) hCK
  have hXlog : X * (1 : ℝ) ≤ X * (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
    mul_le_mul_of_nonneg_left hloge1 (le_of_lt hXpos)
  rw [mul_one] at hXlog
  have hcard_le : ((classSupport j X).card : ℝ) ≤
      X * (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
    (classSupport_card_le_edge j hX).trans hXlog
  calc smoothedClassMoment j Φ X Y m
      = ∑ d0 ∈ classSupport j X, ‖classSVal j d0 Φ Y‖ ^ (2 * m) :=
        smoothedClassMoment_eq j Φ X Y m
    _ ≤ (2 * K) ^ (2 * m) * (((classSupport j X).card : ℝ) +
          Clem * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)) := hsum
    _ ≤ (2 * K) ^ (2 * m) * ((1 + Clem) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hCK
        calc ((classSupport j X).card : ℝ) + Clem * X * (Real.log X) ^ (2 * m ^ 2 - m + 1)
            ≤ X * (Real.log X) ^ (2 * m ^ 2 - m + 1) +
              Clem * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
            add_le_add hcard_le le_rfl
          _ = (1 + Clem) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by ring
    _ = (2 * K) ^ (2 * m) * (1 + Clem) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) * 1 := by ring
    _ ≤ (2 * K) ^ (2 * m) * (1 + Clem) * X * (Real.log X) ^ (2 * m ^ 2 - m + 1) * Y ^ m :=
        mul_le_mul_of_nonneg_left hY1 (by positivity)
    _ = (2 * K) ^ (2 * m) * (1 + Clem) * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by ring

/-- Moment `(4m-2)` de `classWVal` DERIVE de `perron_unsmoothed` (pointwise) :
    `∑ ‖W‖^{4m-2} ≤ K^{4m-2}·Y^{2m-1}·∑(1+I)^{4m-2}` puis skeleton
    `(1+I)^{4m-2} ≤ 2^{4m-2}(1+I^{4m-2})` et moteur `lem42_engine_k2` a
    `m' = 2m-1` (`m > φ ⟹ m' = 2m-1 > √5 > φ`, linarith avec `1 < √5`). -/
theorem perron_unsmoothed_moment (A : GZMergeAtoms)
    (hGRH : DirichletLNonvanishingRightOfHalf) (j : Fin 6) {m : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
      ∑ d₀ ∈ classSupport j X, ‖classWVal j d₀ Y‖ ^ (4 * m - 2) ≤
        C * X * Y ^ (2 * m - 1) *
          (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) := by
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm' : (1 + Real.sqrt 5) / 2 < 2 * m - 1 :=
    two_mul_sub_one_gt_phi_skeleton hm
  have h4m2_nn : (0 : ℝ) ≤ 4 * m - 2 := by linarith
  have he_pos : (0 : ℝ) < 2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1 := by
    nlinarith [sq_nonneg (2 * m - 1 - 1 / 4)]
  obtain ⟨K, hK, hperron⟩ := A.perron_unsmoothed hGRH
  have hlift : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport j X, ∀ t : ℝ,
      ‖classLHalfOf j d0 t‖ ≤ 4 * ‖classLHalfOf j d0 t‖ :=
    fun X _ d0 _ t => classLHalf_le_four_self j d0 t
  have hcont : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport j X,
      Continuous (fun t => ‖classLHalfOf j d0 t‖) :=
    fun X _ d0 hd0 => continuous_norm_classLHalfOf (classSupport_ne_zero hd0)
  obtain ⟨Clem, hClem, hlem⟩ := lem42_engine_k2_of_unit_and_harper hm'
    (le_refl (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1))
    (unit_interval_moment_k2_of_harper hm'
      (A.shifted_core1 hGRH j _ hm') (A.shifted_unit3 hGRH j _ hm') hlift hcont)
    (A.shifted_tail3 hGRH j _ hm') hlift hcont hcont
  refine ⟨(2 * K) ^ (4 * m - 2) * (1 + Clem), by positivity, ?_⟩
  intro X Y hX hYU hYX
  have hXpos : (0 : ℝ) < X := by linarith
  have hYpos : (0 : ℝ) < Y :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hYU
  have hlog1 : 1 ≤ Real.log X := by
    have hXe : Real.exp 1 < X := lt_of_lt_of_le Real.exp_one_lt_three hX
    linarith [Real.log_lt_log (Real.exp_pos 1) hXe, Real.log_exp 1]
  have hloge1 : (1 : ℝ) ≤
      (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) :=
    Real.one_le_rpow hlog1 (le_of_lt he_pos)
  have hCK : (0 : ℝ) ≤ (2 * K) ^ (4 * m - 2) :=
    Real.rpow_nonneg (by linarith) _
  have hKY : (0 : ℝ) ≤ (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) :=
    mul_nonneg hCK (Real.rpow_nonneg hYpos.le _)
  have hsqrt_pow : (Real.sqrt Y) ^ (4 * m - 2) = Y ^ (2 * m - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hYpos.le]
    congr 1; ring
  have hpt : ∀ d0 ∈ classSupport j X,
      ‖classWVal j d0 Y‖ ^ (4 * m - 2) ≤
        (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
          (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
            (4 * m - 2)) := by
    intro d0 hd0
    have hI : (0 : ℝ) ≤
        ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc
        (fun t ht => div_nonneg (norm_nonneg _)
          (by have ht0 := (Set.mem_Icc.mp ht).1; linarith))
    have hbound := hperron j X Y hX hYU hYX d0 hd0
    have h1 : ‖classWVal j d0 Y‖ ^ (4 * m - 2) ≤
        (K * Real.sqrt Y * (1 + ∫ t in Set.Icc (0 : ℝ) X,
          ‖classLHalfOf j d0 t‖ / (1 + t))) ^ (4 * m - 2) :=
      Real.rpow_le_rpow (norm_nonneg _) hbound h4m2_nn
    have h2 : (K * Real.sqrt Y * (1 + ∫ t in Set.Icc (0 : ℝ) X,
          ‖classLHalfOf j d0 t‖ / (1 + t))) ^ (4 * m - 2) =
        K ^ (4 * m - 2) * ((Real.sqrt Y) ^ (4 * m - 2) *
          (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
            (4 * m - 2)) := by
      rw [Real.mul_rpow (mul_nonneg (le_of_lt hK) (Real.sqrt_nonneg _))
            (by linarith),
        Real.mul_rpow (le_of_lt hK) (Real.sqrt_nonneg _)]
      ring
    have h3 : (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
        (4 * m - 2) ≤
        2 ^ (4 * m - 2) * (1 + (∫ t in Set.Icc (0 : ℝ) X,
          ‖classLHalfOf j d0 t‖ / (1 + t)) ^ (4 * m - 2)) := by
      have h := add_rpow_le_two_rpow_mul_skeleton zero_le_one hI h4m2_nn
      rwa [Real.one_rpow] at h
    calc ‖classWVal j d0 Y‖ ^ (4 * m - 2)
        ≤ (K * Real.sqrt Y * (1 + ∫ t in Set.Icc (0 : ℝ) X,
            ‖classLHalfOf j d0 t‖ / (1 + t))) ^ (4 * m - 2) := h1
      _ = K ^ (4 * m - 2) * ((Real.sqrt Y) ^ (4 * m - 2) *
            (1 + ∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
              (4 * m - 2)) := h2
      _ ≤ K ^ (4 * m - 2) * (Y ^ (2 * m - 1) * (2 ^ (4 * m - 2) *
            (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
              (4 * m - 2)))) := by
          rw [hsqrt_pow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hYpos.le _))
            (Real.rpow_nonneg (le_of_lt hK) _)
      _ = (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
            (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
              (4 * m - 2)) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hK)]; ring
  have hsum : (∑ d0 ∈ classSupport j X, ‖classWVal j d0 Y‖ ^ (4 * m - 2)) ≤
      (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
        (((classSupport j X).card : ℝ) +
          Clem * X * (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1)) := by
    calc (∑ d0 ∈ classSupport j X, ‖classWVal j d0 Y‖ ^ (4 * m - 2))
        ≤ ∑ d0 ∈ classSupport j X, (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
            (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
              (4 * m - 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
            ∑ d0 ∈ classSupport j X,
              (1 + (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
                (4 * m - 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
            (((classSupport j X).card : ℝ) +
              ∑ d0 ∈ classSupport j X,
                (∫ t in Set.Icc (0 : ℝ) X, ‖classLHalfOf j d0 t‖ / (1 + t)) ^
                  (4 * m - 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
            (((classSupport j X).card : ℝ) +
              Clem * X * (Real.log X) ^
                (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1)) := by
            apply mul_le_mul_of_nonneg_left _ hKY
            refine add_le_add le_rfl ?_
            have hle := hlem X X hX hXpos (le_refl X)
            rwa [show (2 : ℝ) * (2 * m - 1) = 4 * m - 2 by ring] at hle
  have hXlog : X * (1 : ℝ) ≤
      X * (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) :=
    mul_le_mul_of_nonneg_left hloge1 (le_of_lt hXpos)
  rw [mul_one] at hXlog
  have hcard_le : ((classSupport j X).card : ℝ) ≤
      X * (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) :=
    (classSupport_card_le_edge j hX).trans hXlog
  calc ∑ d₀ ∈ classSupport j X, ‖classWVal j d₀ Y‖ ^ (4 * m - 2)
      ≤ (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
          (((classSupport j X).card : ℝ) +
            Clem * X * (Real.log X) ^
              (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1)) := hsum
    _ ≤ (2 * K) ^ (4 * m - 2) * Y ^ (2 * m - 1) *
          ((1 + Clem) * X * (Real.log X) ^
            (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hKY
        calc ((classSupport j X).card : ℝ) +
              Clem * X * (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1)
            ≤ X * (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) +
              Clem * X * (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) :=
            add_le_add hcard_le le_rfl
          _ = (1 + Clem) * X * (Real.log X) ^
                (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) := by ring
    _ = (2 * K) ^ (4 * m - 2) * (1 + Clem) * X * Y ^ (2 * m - 1) *
          (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) := by ring

/-- **Champ `edge_moment`** : deux branches `X^{1/25} ≤ Y` (Cauchy-Schwarz
    `edge_moment_of_diff_skeleton` sur `edge_square` + `perron_unsmoothed`
    + `smoothed_moment` a `m' = 2m - 1`) et `Y < X^{1/25}`
    (`edge_moment_small_Y`). -/
theorem edge_moment_field (A : GZMergeAtoms)
    (hGRH : DirichletLNonvanishingRightOfHalf) (j : Fin 6) {m : ℝ}
    (hm : (1 + Real.sqrt 5) / 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 3 ≤ X → 10 ≤ Y → Y ≤ X →
      edgeClassMoment j (gzPhiU (X ^ (1 / 25 : ℝ))) X Y m ≤ C * X * Y ^ m := by
  have hsqrt5 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  obtain ⟨C1e, hC1e, hedge⟩ := A.edge_square
  obtain ⟨Cp, hCp, hperron⟩ := perron_unsmoothed_moment A hGRH j hm
  obtain ⟨Cs3, hCs3, hSm3⟩ :=
    smoothed_moment_field A hGRH j (two_mul_sub_one_gt_phi_skeleton hm)
  obtain ⟨Clg, hClg, hcore⟩ := edge_moment_of_diff_skeleton hm1
    (by norm_num : (0 : ℝ) < 1 / 50)
    (show (0 : ℝ) ≤ 2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1 by
      nlinarith [sq_nonneg (2 * m - 1 - 1 / 4)]) hC1e hCp hCs3
  obtain ⟨Csm, hCsm, hsm⟩ :=
    edge_moment_small_Y gzPhiU gzPhiU_one gzPhiU_bdd j m hm_pos
  refine ⟨Clg + Csm, by linarith, ?_⟩
  intro X Y hX hY hYX
  set Φ := gzPhiU (X ^ (1 / 25 : ℝ))
  by_cases hYU : X ^ (1 / 25 : ℝ) ≤ Y
  · -- grande plage : Cauchy-Schwarz via edge_moment_of_diff_skeleton
    have hsq : (∑ d0 ∈ classSupport j X, ‖classEVal j d0 Φ Y‖ ^ 2) ≤
        C1e * X ^ (1 - (1 : ℝ) / 50) * Y := by
      have h := hedge j X Y hX hY hYU hYX
      rwa [show (49 / 50 : ℝ) = 1 - 1 / 50 by norm_num] at h
    have hW := hperron X Y hX hYU hYX
    have hS : (∑ d0 ∈ classSupport j X, ‖classSVal j d0 Φ Y‖ ^ (4 * m - 2)) ≤
        Cs3 * X * Y ^ (2 * m - 1) *
          (Real.log X) ^ (2 * (2 * m - 1) ^ 2 - (2 * m - 1) + 1) := by
      have hsm := hSm3 X Y hX hY hYX
      rw [smoothedClassMoment_eq] at hsm
      refine le_trans (le_of_eq ?_) hsm
      refine Finset.sum_congr rfl fun d _ => ?_
      exact congrArg (‖classSVal j d Φ Y‖ ^ ·)
        (show (4 : ℝ) * m - 2 = 2 * (2 * m - 1) by ring)
    have hle := hcore X Y (classSupport j X)
      (fun d => classEVal j d Φ Y) (fun d => classWVal j d Y) (fun d => classSVal j d Φ Y)
      hX (by linarith) (fun d _ => classEVal_eq_sub j d Φ Y) hsq hW hS
    rw [edgeClassMoment_eq]
    calc (∑ d0 ∈ classSupport j X, ‖classEVal j d0 Φ Y‖ ^ (2 * m))
        ≤ Clg * X * Y ^ m := hle
      _ = Clg * (X * Y ^ m) := by ring
      _ ≤ (Clg + Csm) * (X * Y ^ m) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (le_of_lt hCsm) : Clg ≤ Clg + Csm)
            (by positivity : (0 : ℝ) ≤ X * Y ^ m)
      _ = (Clg + Csm) * X * Y ^ m := by ring
  · -- petite plage : borne pointwise + cardinal
    have hYU' : Y < X ^ (1 / 25 : ℝ) := lt_of_not_ge hYU
    calc edgeClassMoment j Φ X Y m
        ≤ Csm * X * Y ^ m := hsm X Y hX hY hYU'
      _ = Csm * (X * Y ^ m) := by ring
      _ ≤ (Clg + Csm) * (X * Y ^ m) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (le_of_lt hClg) : Csm ≤ Clg + Csm)
            (by positivity : (0 : ℝ) ≤ X * Y ^ m)
      _ = (Clg + Csm) * X * Y ^ m := by ring

/-- **Instanciation complete de `GZMidRangeInputs`** : `ΦU := gzPhiU`,
    `hΦ_one := gzPhiU_one`, `hΦ_bdd := gzPhiU_bdd`, `edge_moment` /
    `smoothed_moment` via les atomes `A`. -/
noncomputable def gzMidRangeInputs_of_atoms (A : GZMergeAtoms) : GZMidRangeInputs where
  ΦU := gzPhiU
  hΦ_one := gzPhiU_one
  hΦ_bdd := gzPhiU_bdd
  edge_moment := fun hGRH j _m hm => edge_moment_field A hGRH j hm
  smoothed_moment := fun hGRH j _m hm => smoothed_moment_field A hGRH j hm

/-- **Theoreme final** : sous les atomes `GZMergeAtoms`, le backbone minimal
    de Jutila (`primClassMoment ≤ C·X·Y^m·(log X)^{2m²-m+1}`, six classes) est
    instancie. `A` empaquette le contenu de `GZMasterAtoms.harper_loop_assembly`,
    `GZMasterAtoms.hb95_cor2` et le Perron tronque pointwise
    `perron_unsmoothed` (MV Thm 5.2 + GZ lem 4.2). -/
theorem minimalJutilaBackbone_of_atoms (A : GZMergeAtoms) : MinimalJutilaBackbone :=
  MinimalJutilaBackbone.ofGZ (gzMidRangeInputs_of_atoms A)

/-! ## SECTION I : reduction du champ `edge_square` au crible HB95

Le champ `edge_square` de `GZMergeAtoms` est ici REDUIT a l'unique hypothese
de crible `HB95SieveHyp` (atome litterature Heath-Brown 1995, corollaire 2 —
forme "Odd + Squarefree" deja employee dans `GzEdgeSquare`, elle-meme
specialisation de `GZMasterAtoms.hb95_cor2` par `GzEdgeHb95Adapter`) : la
decomposition de Kronecker `ClassV2JacobiDecomp` est PROUVEE pour les classes
`j ∈ {0, 1}` (F1/F2, `χ = J(·|d₀)`), et pour `j ∈ {2, ..., 5}` (F3-F6,
`χ = ψ·J` aux niveaux `4·d₀`, `8·d₀`) le repli `4^k` est remplace par le pli
impair direct (`χ(n) = 0` pour `n` pair, `χ(n₁) = ψ(n₁)·J(n₁|d₀)` pour `n₁`
impair — `mul_four_pow` est structurellement faux pour ces classes puisque
`χ(4^k·n₁) = 0 ≠ χ(n₁)`). Tout le contenu est inline depuis
`merge/v3/GzEdgeSquare.lean` et `merge/v3/EdgeKronecker.lean`. -/

/- ### I.1 Utilitaires combinatoires (copie `GzEdgeSquare.lean` §1) -/

private lemma norm_add_sq_le_two_mul_aux (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h1 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private def v2D (n : ℕ) : ℕ × Fin 2 × ℕ :=
  let v := n.factorization 2
  (v / 2, ⟨v % 2, Nat.mod_lt _ (by norm_num)⟩, n / 2 ^ v)

private lemma v2D_spec {n : ℕ} (hn : n ≠ 0) :
    Odd (v2D n).2.2 ∧ n = 2 ^ ((v2D n).2.1 : ℕ) * 4 ^ (v2D n).1 * (v2D n).2.2 := by
  dsimp only [v2D]
  set v := n.factorization 2
  have hdvd : 2 ^ v ∣ n := Nat.ordProj_dvd n 2
  have hnot2 : ¬ 2 ∣ n / 2 ^ v := Nat.not_dvd_ordCompl Nat.prime_two hn
  have hodd : Odd (n / 2 ^ v) := Nat.not_even_iff_odd.mp (fun h => hnot2 (even_iff_two_dvd.mp h))
  refine ⟨hodd, ?_⟩
  have hv : v = v % 2 + 2 * (v / 2) := by omega
  calc n = 2 ^ v * (n / 2 ^ v) := (Nat.mul_div_cancel' hdvd).symm
    _ = 2 ^ (v % 2 + 2 * (v / 2)) * (n / 2 ^ v) := by rw [← hv]
    _ = 2 ^ (v % 2) * (2 ^ 2) ^ (v / 2) * (n / 2 ^ v) := by rw [pow_add, pow_mul]
    _ = 2 ^ (v % 2) * 4 ^ (v / 2) * (n / 2 ^ v) := by norm_num

/-- Décomposition par parité de `v₂(n)` générique sur tout `AddCommMonoid α` (utilisée pour `ℂ` et `ℝ`). -/
private lemma sum_filter_v2_parity_gen {α : Type*} [AddCommMonoid α]
    {N : ℕ} (r : Fin 2) (f : ℕ → α) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization 2 % 2 = (r : ℕ)), f n) =
      ∑ n1 ∈ Finset.Icc 1 N,
        if Odd n1 then
          ∑ k ∈ Finset.range (Nat.log2 N + 1),
            if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then f (2 ^ (r : ℕ) * 4 ^ k * n1) else 0
        else 0 := by
  set T := ((Finset.Icc 1 N).filter Odd ×ˢ Finset.range (Nat.log2 N + 1)).filter
    fun p => 2 ^ (r : ℕ) * 4 ^ p.2 * p.1 ≤ N
  have hrhs : (∑ n1 ∈ Finset.Icc 1 N, if Odd n1 then
        ∑ k ∈ Finset.range (Nat.log2 N + 1),
          if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then f (2 ^ (r : ℕ) * 4 ^ k * n1) else 0 else 0) =
      ∑ p ∈ T, f (2 ^ (r : ℕ) * 4 ^ p.2 * p.1) := by
    dsimp only [T]
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
  rw [hrhs]
  refine Finset.sum_bij (fun n _ => ((v2D n).2.2, (v2D n).1)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hsp := v2D_spec hn0
    set k := (v2D n).1
    set n1 := (v2D n).2.2
    have hr_eq : n.factorization 2 % 2 = r := hn.2
    have heq : n = 2 ^ (r : ℕ) * 4 ^ k * n1 := by
      have h2 : n = 2 ^ (n.factorization 2 % 2) * 4 ^ k * n1 := hsp.2
      rwa [hr_eq] at h2
    have hn1_pos : 1 ≤ n1 := Nat.one_le_iff_ne_zero.mpr fun h0 => hn0 (by simp [heq, h0])
    have hn1_le : n1 ≤ N := le_trans (Nat.le_mul_of_pos_left n1 (by positivity)) (heq ▸ hn.1.2)
    have hk_le : k ≤ Nat.log2 N := by
      have h2k : 2 ^ k ≤ N := by
        have h1 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
        have h2 : 4 ^ k ≤ 2 ^ (r : ℕ) * 4 ^ k * n1 := by
          calc 4 ^ k = 1 * 4 ^ k * 1 := by ring
            _ ≤ 2 ^ (r : ℕ) * 4 ^ k * n1 := by gcongr; exact Nat.one_le_pow _ _ (by norm_num)
        omega
      exact (Nat.le_log2 (by omega : N ≠ 0)).mpr h2k
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨⟨⟨hn1_pos, hn1_le⟩, hsp.1⟩, Nat.lt_succ_of_le hk_le⟩, heq ▸ hn.1.2⟩
  · intro n hn m hm heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn hm
    simp only [Prod.mk.injEq] at heq
    have hsn := v2D_spec (by omega : n ≠ 0)
    have hsm := v2D_spec (by omega : m ≠ 0)
    have hsn' : n = 2 ^ (r : ℕ) * 4 ^ (v2D n).1 * (v2D n).2.2 := by
      have h2 : n = 2 ^ (n.factorization 2 % 2) * 4 ^ (v2D n).1 * (v2D n).2.2 := hsn.2
      rwa [hn.2] at h2
    have hsm' : m = 2 ^ (r : ℕ) * 4 ^ (v2D m).1 * (v2D m).2.2 := by
      have h2 : m = 2 ^ (m.factorization 2 % 2) * 4 ^ (v2D m).1 * (v2D m).2.2 := hsm.2
      rwa [hm.2] at h2
    calc n = 2 ^ (r : ℕ) * 4 ^ (v2D n).1 * (v2D n).2.2 := hsn'
      _ = 2 ^ (r : ℕ) * 4 ^ (v2D m).1 * (v2D m).2.2 := by rw [heq.1, heq.2]
      _ = m := hsm'.symm
  · intro p hp
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    set n := 2 ^ (r : ℕ) * 4 ^ p.2 * p.1
    have hn_pos : 1 ≤ n :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) hp.1.1.1.1
    have hfac2 : n.factorization 2 = (r : ℕ) + 2 * p.2 := by
      have hp1_ne : p.1 ≠ 0 := by omega
      have h4 : (4 : ℕ) ^ p.2 = 2 ^ (2 * p.2) := by rw [pow_mul]; norm_num
      have hn_eq : n = 2 ^ ((r : ℕ) + 2 * p.2) * p.1 := by simp only [n, h4, pow_add]
      have hp1_fac0 : p.1.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h =>
          (Nat.not_even_iff_odd.mpr hp.1.1.2) (even_iff_two_dvd.mpr h))
      rw [hn_eq, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hp1_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hp1_fac0, add_zero]
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hp.2⟩, by
      rw [hfac2]; have := r.isLt; omega⟩, ?_⟩
    ext
    · dsimp [v2D]; rw [hfac2]
      have h4 : (4 : ℕ) ^ p.2 = 2 ^ (2 * p.2) := by rw [pow_mul]; norm_num
      have hn_eq : n = 2 ^ ((r : ℕ) + 2 * p.2) * p.1 := by simp only [n, h4, pow_add]
      rw [hn_eq, Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)]
    · dsimp [v2D]; rw [hfac2]; have := r.isLt; omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hsp := v2D_spec (by omega : n ≠ 0)
    have h2 : n = 2 ^ (n.factorization 2 % 2) * 4 ^ (v2D n).1 * (v2D n).2.2 := hsp.2
    rw [hn.2] at h2
    exact congrArg f h2

private def sf (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, if Odd (n.factorization p) then p else 1

private def sr (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

private lemma eq_sf_mul_sr_sq {n : ℕ} (hn : n ≠ 0) : n = sf n * (sr n) ^ 2 := by
  unfold sf sr
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hprod_eq : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod_eq]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul]
  by_cases hodd : Odd (n.factorization p)
  · simp only [hodd, ↓reduceIte, ← pow_succ']
    congr 1; rcases hodd with ⟨k, hk⟩; omega
  · simp only [hodd, ↓reduceIte, one_mul]
    congr 1; have hev := Nat.not_odd_iff_even.mp hodd; rcases hev with ⟨k, hk⟩; omega

private lemma sf_mem_Icc {n B : ℕ} (hn : 1 ≤ n) (hnB : n ≤ B) : 1 ≤ sf n ∧ sf n ≤ B := by
  have hn0 : n ≠ 0 := by omega
  have hdec := eq_sf_mul_sr_sq hn0
  have hsf0 : sf n ≠ 0 := fun h => hn0 (by rw [hdec, h]; simp)
  have hsr0 : sr n ≠ 0 := fun h => hn0 (by rw [hdec, h]; simp)
  have hsr_sq : 1 ≤ (sr n) ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hsr0)
  have hle : sf n ≤ n := by
    calc sf n = sf n * 1 := (mul_one _).symm
      _ ≤ sf n * (sr n) ^ 2 := Nat.mul_le_mul_left _ hsr_sq
      _ = n := hdec.symm
  exact ⟨by omega, le_trans hle hnB⟩

private lemma sf_eq_prod_superset {a : ℕ} {S : Finset ℕ} (hsub : a.primeFactors ⊆ S) :
    sf a = ∏ p ∈ S, if Odd (a.factorization p) then p else 1 := by
  unfold sf
  refine Finset.prod_subset hsub fun p _ hpnot => ?_
  have h0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
    simpa [Nat.support_factorization] using hpnot)
  simp [h0]

private lemma sf_eq_of_isSquare_mul {n1 n2 : ℕ} (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0)
    (hsq : IsSquare (n1 * n2)) : sf n1 = sf n2 := by
  have hpar : ∀ p : ℕ, Odd (n1.factorization p) ↔ Odd (n2.factorization p) := fun p => by
    rcases hsq with ⟨m, hm⟩
    have hev : Even ((n1 * n2).factorization p) := by
      rw [hm, ← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    rw [Nat.factorization_mul hn1 hn2, Finsupp.add_apply, Nat.even_add] at hev
    simp only [← Nat.not_even_iff_odd]; tauto
  rw [sf_eq_prod_superset Finset.subset_union_left,
    sf_eq_prod_superset (S := n1.primeFactors ∪ n2.primeFactors) Finset.subset_union_right]
  exact Finset.prod_congr rfl fun p _ => by simp only [hpar p]

private lemma harmonic_sum_le_one_add_log_aux {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1pos.ne' hmpos.ne']
        have hexp : Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
          have h1 := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
          have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = -(1 / ((m + 1 : ℕ) : ℝ)) + 1 := by
            push_cast; field_simp [hm1pos.ne']; ring
          rw [← h2, Real.exp_neg] at h1
          have h3 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
            calc (m : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
                ≤ (Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))⁻¹ *
                    Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
          rw [le_div_iff₀ hmpos]
          have h4 := mul_le_mul_of_nonneg_right h3 hm1pos.le
          have hlhs : (m : ℝ) / ((m + 1 : ℕ) : ℝ) * Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              ((m + 1 : ℕ) : ℝ) = Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * (m : ℝ) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hm1pos.ne', mul_comm]
          linarith
        calc (1 : ℝ) / ((m + 1 : ℕ) : ℝ) = Real.log (Real.exp ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) :=
              (Real.log_exp _).symm
          _ ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := Real.log_le_log (Real.exp_pos _) hexp
      linarith [ih hm1]

/-!
### I.2 Comptage des paires `m1 * m2 = □` sur tout intervalle `[A, B]` -/

private lemma nat_sq_le_self_add_two_mul_sq (c : ℕ) {L : ℝ} (_hL : 0 ≤ L) (hc : (c : ℝ) ≤ 1 + L) :
    (c : ℝ) ^ 2 ≤ (c : ℝ) + 2 * L ^ 2 := by
  rcases c with _ | _ | k
  · simp; positivity
  · simp; positivity
  · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ L := by push_cast at hc ⊢; linarith
    have hk1_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hk1_nn hk1 2
    have h2 : ((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith

/-- Borne exacte du nombre de paires `(m1, m2) ∈ [A, B]²` de produit carré :
valide pour tout intervalle `[A, B]` (`1 ≤ A ≤ B`), aussi bien court (bord droit `[N-H, N]`)
que large (bord gauche `[1, H]`). Copie verbatim `GzEdgeSquare.card_square_pairs_Icc_le`. -/
theorem card_square_pairs_Icc_le [DecidablePred (IsSquare : ℕ → Prop)]
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ m1 ∈ Finset.Icc A B, ∑ m2 ∈ Finset.Icc A B,
      if IsSquare (m1 * m2) then (1 : ℝ) else 0)
    ≤ ((B - A + 1 : ℕ) : ℝ) * (3 + 2 * Real.log (B : ℝ)) := by
  have hB1 : 1 ≤ B := le_trans hA hAB
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  set H : ℕ := B - A + 1
  have hHB : H ≤ B := by omega
  let c : ℕ → ℕ := fun s => ((Finset.Icc A B).filter (fun m => sf m = s)).card
  have hmaps : ∀ m ∈ Finset.Icc A B, sf m ∈ Finset.Icc 1 B := fun m hm => by
    simp only [Finset.mem_Icc] at hm ⊢
    exact sf_mem_Icc (by omega) hm.2
  have hlhs_le : (∑ m1 ∈ Finset.Icc A B, ∑ m2 ∈ Finset.Icc A B,
      if IsSquare (m1 * m2) then (1 : ℝ) else 0) ≤
      ∑ s ∈ Finset.Icc 1 B, (c s : ℝ) ^ 2 := by
    have hstep1 : (∑ m1 ∈ Finset.Icc A B, ∑ m2 ∈ Finset.Icc A B,
        if IsSquare (m1 * m2) then (1 : ℝ) else 0) ≤
        ∑ m1 ∈ Finset.Icc A B, ∑ m2 ∈ Finset.Icc A B,
          if sf m1 = sf m2 then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun m1 hm1 => Finset.sum_le_sum fun m2 hm2 => ?_
      simp only [Finset.mem_Icc] at hm1 hm2
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (sf_eq_of_isSquare_mul (by omega) (by omega) h1) h2
      · exact zero_le_one
      · exact le_rfl
    refine hstep1.trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    calc ∑ m1 ∈ (Finset.Icc A B).filter (fun m => sf m = s),
          ∑ m2 ∈ Finset.Icc A B, (if sf m1 = sf m2 then (1 : ℝ) else 0)
        = ∑ _m1 ∈ (Finset.Icc A B).filter (fun m => sf m = s), (c s : ℝ) := by
            refine Finset.sum_congr rfl fun m1 hm1 => ?_
            have hsf1 : sf m1 = s := (Finset.mem_filter.mp hm1).2
            have hcongr : (∑ m2 ∈ Finset.Icc A B, if sf m1 = sf m2 then (1 : ℝ) else 0) =
                ∑ m2 ∈ Finset.Icc A B, if sf m2 = s then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun m2 _ => by
                have hiff : (sf m1 = sf m2) ↔ (sf m2 = s) := by rw [hsf1, eq_comm]
                simp only [hiff]
            rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (c s : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, sq]
  have hsum_c : (∑ s ∈ Finset.Icc 1 B, (c s : ℝ)) = (H : ℝ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at h1
    rw [show B + 1 - A = H by omega] at h1
    exact h1
  let F : ℕ → Finset ℕ := fun s => ((Finset.Icc A B).filter (fun m => sf m = s)).image sr
  have hcard_F : ∀ s : ℕ, (F s).card = c s := fun s => by
    refine Finset.card_image_of_injOn fun m1 hm1 m2 hm2 heq => ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
    have h1 := eq_sf_mul_sr_sq (by omega : m1 ≠ 0)
    have h2 := eq_sf_mul_sr_sq (by omega : m2 ≠ 0)
    rw [h1, h2, hm1.2, hm2.2, heq]
  have hmem_F : ∀ s a, a ∈ F s → 1 ≤ a ∧ A ≤ s * a ^ 2 ∧ s * a ^ 2 ≤ B := by
    intro s a ha
    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm_eq := eq_sf_mul_sr_sq (by omega : m ≠ 0)
    rw [hm.2] at hm_eq
    have ha1 : 1 ≤ sr m := by
      by_contra h0
      have hsr0 : sr m = 0 := by omega
      rw [hsr0] at hm_eq; simp at hm_eq; omega
    exact ⟨ha1, hm_eq ▸ hm.1.1, hm_eq ▸ hm.1.2⟩
  refine hlhs_le.trans ?_
  by_cases h2H : 2 * H ≤ B
  · have hterm : ∀ s ∈ Finset.Icc 1 B,
        (c s : ℝ) ^ 2 ≤ (c s : ℝ) + 2 * ((H : ℝ) ^ 2 / (B : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      set L : ℝ := (H : ℝ) / Real.sqrt ((s : ℝ) * (B : ℝ))
      have hLnn : 0 ≤ L := by positivity
      have hcs_le : (c s : ℝ) ≤ 1 + L := by
        by_cases hle1 : (F s).card ≤ 1
        · rw [← hcard_F s]
          have : ((F s).card : ℝ) ≤ 1 := by exact_mod_cast hle1
          linarith
        · have hne : (F s).Nonempty := Finset.card_pos.mp (by omega)
          set a_min := (F s).min' hne
          set a_max := (F s).max' hne
          have hsub : F s ⊆ Finset.Icc a_min a_max := fun a ha =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ a ha, Finset.le_max' _ a ha⟩
          have hcle : (F s).card ≤ a_max + 1 - a_min := by
            simpa [Nat.card_Icc] using Finset.card_le_card hsub
          have hmin_le_max : a_min ≤ a_max := Finset.min'_le _ a_max (Finset.max'_mem _ hne)
          have hcard_diff : (c s : ℝ) ≤ 1 + ((a_max : ℝ) - (a_min : ℝ)) := by
            rw [← hcard_F s]
            have hR : ((F s).card : ℝ) + (a_min : ℝ) ≤ (a_max : ℝ) + 1 := by
              exact_mod_cast (by omega : (F s).card + a_min ≤ a_max + 1)
            linarith
          have hmin_prop := hmem_F s a_min (Finset.min'_mem _ hne)
          have hmax_prop := hmem_F s a_max (Finset.max'_mem _ hne)
          have hB2A : B ≤ 2 * A := by omega
          have hA_le : (A : ℝ) ≤ (s : ℝ) * (a_min : ℝ) ^ 2 := by exact_mod_cast hmin_prop.2.1
          have hB_ge : (s : ℝ) * (a_max : ℝ) ^ 2 ≤ (B : ℝ) := by exact_mod_cast hmax_prop.2.2
          have hB2A_R : (B : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hB2A
          have hmin_le_max_R : (a_min : ℝ) ≤ (a_max : ℝ) := by exact_mod_cast hmin_le_max
          have hBA_le_H : (B : ℝ) - (A : ℝ) ≤ (H : ℝ) := by
            have hR : (B : ℝ) ≤ (A : ℝ) + (H : ℝ) := by exact_mod_cast (by omega : B ≤ A + H)
            linarith
          have hsum_ge : 4 * (a_min : ℝ) ^ 2 ≤ ((a_max : ℝ) + (a_min : ℝ)) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) a_min]
          have hs_sum_ge : (B : ℝ) ≤ (s : ℝ) * ((a_max : ℝ) + (a_min : ℝ)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsum_ge hspos.le
            linarith
          have hsq_lb : (s : ℝ) * (B : ℝ) ≤ ((s : ℝ) * ((a_max : ℝ) + (a_min : ℝ))) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hs_sum_ge hspos.le
            linarith
          have hsqrt_le : Real.sqrt ((s : ℝ) * (B : ℝ)) ≤ (s : ℝ) * ((a_max : ℝ) + (a_min : ℝ)) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ (s : ℝ) * ((a_max : ℝ) + (a_min : ℝ)))]
            exact Real.sqrt_le_sqrt hsq_lb
          have hdiff_mul : ((a_max : ℝ) - (a_min : ℝ)) * Real.sqrt ((s : ℝ) * (B : ℝ)) ≤ (H : ℝ) := by
            calc ((a_max : ℝ) - (a_min : ℝ)) * Real.sqrt ((s : ℝ) * (B : ℝ))
                ≤ ((a_max : ℝ) - (a_min : ℝ)) * ((s : ℝ) * ((a_max : ℝ) + (a_min : ℝ))) :=
                  mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
              _ = (s : ℝ) * (a_max : ℝ) ^ 2 - (s : ℝ) * (a_min : ℝ) ^ 2 := by ring
              _ ≤ (B : ℝ) - (A : ℝ) := by linarith
              _ ≤ (H : ℝ) := hBA_le_H
          have hdiff_le : (a_max : ℝ) - (a_min : ℝ) ≤ L :=
            (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hdiff_mul
          linarith
      have hLsq : L ^ 2 = ((H : ℝ) ^ 2 / (B : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
        dsimp only [L]
        rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      exact (nat_sq_le_self_add_two_mul_sq (c s) hLnn hcs_le).trans_eq (by rw [hLsq]; ring)
    calc ∑ s ∈ Finset.Icc 1 B, (c s : ℝ) ^ 2
        ≤ ∑ s ∈ Finset.Icc 1 B, ((c s : ℝ) + 2 * ((H : ℝ) ^ 2 / (B : ℝ)) * ((1 : ℝ) / (s : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ s ∈ Finset.Icc 1 B, (c s : ℝ)) +
            2 * ((H : ℝ) ^ 2 / (B : ℝ)) * ∑ s ∈ Finset.Icc 1 B, (1 : ℝ) / (s : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (H : ℝ) + 2 * ((H : ℝ) ^ 2 / (B : ℝ)) * (1 + Real.log (B : ℝ)) := by
          rw [hsum_c]
          gcongr
          exact harmonic_sum_le_one_add_log_aux hB1
      _ ≤ (H : ℝ) + 2 * (H : ℝ) * (1 + Real.log (B : ℝ)) := by
          have hH2B : (H : ℝ) ^ 2 / (B : ℝ) ≤ (H : ℝ) := by
            rw [div_le_iff₀ hBpos]
            have hHB_R : (H : ℝ) ≤ (B : ℝ) := by exact_mod_cast hHB
            nlinarith [Nat.cast_nonneg (α := ℝ) H]
          have hlog_nn : 0 ≤ 1 + Real.log (B : ℝ) := by
            have hB1_R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
            linarith [Real.log_nonneg hB1_R]
          nlinarith
      _ = (H : ℝ) * (3 + 2 * Real.log (B : ℝ)) := by ring
  · have hterm : ∀ s ∈ Finset.Icc 1 B, (c s : ℝ) ^ 2 ≤ (B : ℝ) * ((1 : ℝ) / (s : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : F s ⊆ Finset.Icc 1 ⌊Real.sqrt ((B : ℝ) / (s : ℝ))⌋₊ := by
        intro a ha
        have hap := hmem_F s a ha
        have hsq : (a : ℝ) ^ 2 ≤ (B : ℝ) / (s : ℝ) := by
          rw [le_div_iff₀ hspos]
          have hnat : a ^ 2 * s ≤ B := by nlinarith [hap.2.2]
          exact_mod_cast hnat
        have hale : (a : ℝ) ≤ Real.sqrt ((B : ℝ) / (s : ℝ)) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg a)]
          exact Real.sqrt_le_sqrt hsq
        exact Finset.mem_Icc.mpr ⟨hap.1, Nat.le_floor hale⟩
      have hcle : (c s : ℝ) ≤ Real.sqrt ((B : ℝ) / (s : ℝ)) := by
        rw [← hcard_F s]
        have hc : (F s).card ≤ ⌊Real.sqrt ((B : ℝ) / (s : ℝ))⌋₊ := by
          calc (F s).card ≤ (Finset.Icc 1 ⌊Real.sqrt ((B : ℝ) / (s : ℝ))⌋₊).card :=
                Finset.card_le_card hsub
            _ = ⌊Real.sqrt ((B : ℝ) / (s : ℝ))⌋₊ := by simp
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
      calc (c s : ℝ) ^ 2 ≤ (Real.sqrt ((B : ℝ) / (s : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcle 2
        _ = (B : ℝ) / (s : ℝ) := Real.sq_sqrt (by positivity)
        _ = (B : ℝ) * ((1 : ℝ) / (s : ℝ)) := by ring
    calc ∑ s ∈ Finset.Icc 1 B, (c s : ℝ) ^ 2
        ≤ ∑ s ∈ Finset.Icc 1 B, (B : ℝ) * ((1 : ℝ) / (s : ℝ)) := Finset.sum_le_sum hterm
      _ = (B : ℝ) * ∑ s ∈ Finset.Icc 1 B, (1 : ℝ) / (s : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log_aux hB1) hBpos.le
      _ ≤ (2 * (H : ℝ)) * (1 + Real.log (B : ℝ)) := by
          have hB2H : (B : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : B ≤ 2 * H)
          have hlog_nn : 0 ≤ 1 + Real.log (B : ℝ) := by
            have hB1_R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
            linarith [Real.log_nonneg hB1_R]
          exact mul_le_mul_of_nonneg_right hB2H hlog_nn
      _ ≤ (H : ℝ) * (3 + 2 * Real.log (B : ℝ)) := by
          have hHnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
          linarith

/-!
### I.3 Repli `4^k` -> paires carrees sur `[A, B]` (copie `GzEdgeSquare` §3) -/

/-- Coefficient replié `b_r(n1)` issu de `edge_4k_jacobi_decomp_core` (`r = 0` ou `r = 1`). -/
def edgeFoldCoeff (N : ℕ) (r : Fin 2) (eps_rec w : ℕ → ℂ) (n1 : ℕ) : ℂ :=
  if Odd n1 then
    eps_rec n1 * ∑ k ∈ Finset.range (Nat.log2 N + 1),
      if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then w (2 ^ (r : ℕ) * 4 ^ k * n1) else 0
  else 0

private lemma edge_decomp_fold {N : ℕ} (w : ℕ → ℂ) (d0 : ℕ)
    (χ eps_rec : ℕ → ℂ)
    (hrec : ∀ n1 : ℕ, Odd n1 → χ n1 = eps_rec n1 * (jacobiSym (n1 : ℤ) d0 : ℂ))
    (hmul4 : ∀ k n1 : ℕ, Odd n1 → χ (4 ^ k * n1) = χ n1)
    (hmul24 : ∀ k n1 : ℕ, Odd n1 → χ (2 * 4 ^ k * n1) = χ 2 * χ n1)
    (hχ2 : ‖χ 2‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 N, w n * χ n‖ ^ 2 ≤
      2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
            edgeFoldCoeff N 0 eps_rec w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2 +
      2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
            edgeFoldCoeff N 1 eps_rec w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2 := by
  have hpart : (∑ n ∈ Finset.Icc 1 N, w n * χ n) =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization 2 % 2 = 0), w n * χ n) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization 2 % 2 = 1), w n * χ n) := by
    have hneq : (Finset.Icc 1 N).filter (fun n => ¬ n.factorization 2 % 2 = 0) =
        (Finset.Icc 1 N).filter (fun n => n.factorization 2 % 2 = 1) := by
      ext n; simp only [Finset.mem_filter]
      exact and_congr_right fun _ => by constructor <;> intro h <;> omega
    rw [← hneq, Finset.sum_filter_add_sum_filter_not]
  have hS0 : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization 2 % 2 = 0), w n * χ n) =
      ∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
        edgeFoldCoeff N 0 eps_rec w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ) := by
    have h0 := sum_filter_v2_parity_gen (N := N) (0 : Fin 2) (fun n => w n * χ n)
    simp only [Fin.val_zero, pow_zero, one_mul] at h0
    rw [h0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    by_cases hodd : Odd n1
    · simp only [edgeFoldCoeff, hodd, ↓reduceIte, Fin.val_zero, pow_zero, one_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [hmul4 k n1 hodd, hrec n1 hodd]; ring
      · simp
    · simp [hodd]
  have hS1 : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization 2 % 2 = 1), w n * χ n) =
      χ 2 * ∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
        edgeFoldCoeff N 1 eps_rec w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ) := by
    have h1 := sum_filter_v2_parity_gen (N := N) (1 : Fin 2) (fun n => w n * χ n)
    simp only [Fin.val_one, pow_one] at h1
    rw [h1, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    by_cases hodd : Odd n1
    · simp only [edgeFoldCoeff, hodd, ↓reduceIte, Fin.val_one, pow_one]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [hmul24 k n1 hodd, hrec n1 hodd]; ring
      · simp
    · simp [hodd]
  rw [hpart, hS0, hS1]
  refine (norm_add_sq_le_two_mul_aux _ _).trans ?_
  rw [norm_mul, mul_pow]
  have hχ2sq : ‖χ 2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (χ 2)]
  nlinarith [sq_nonneg ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
    edgeFoldCoeff N 1 eps_rec w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖]

/-- Dépliage de la somme des paires carrées de `edgeFoldCoeff` vers la somme des paires carrées de `w`. -/
lemma edge_fold_square_pairs_le [DecidablePred (IsSquare : ℕ → Prop)]
    {N : ℕ} (r : Fin 2) (eps_rec w : ℕ → ℂ)
    (heps : ∀ n1 : ℕ, ‖eps_rec n1‖ ≤ 1) :
    (∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
      if IsSquare (n1 * n2) then
        ‖edgeFoldCoeff N r eps_rec w n1‖ * ‖edgeFoldCoeff N r eps_rec w n2‖
      else 0)
    ≤ ∑ m1 ∈ Finset.Icc 1 N, ∑ m2 ∈ Finset.Icc 1 N,
        if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0 := by
  let F : ℕ → ℝ := fun n1 =>
    if Odd n1 then
      ∑ k ∈ Finset.range (Nat.log2 N + 1),
        if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then ‖w (2 ^ (r : ℕ) * 4 ^ k * n1)‖ else 0
    else 0
  have hF_nn : ∀ n1, 0 ≤ F n1 := fun n1 => by
    dsimp only [F]; split_ifs
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    · exact le_rfl
  have hF : ∀ n1, ‖edgeFoldCoeff N r eps_rec w n1‖ ≤ F n1 := fun n1 => by
    by_cases hodd : Odd n1
    · simp only [edgeFoldCoeff, F, hodd, ↓reduceIte, norm_mul]
      calc ‖eps_rec n1‖ * ‖∑ k ∈ Finset.range (Nat.log2 N + 1),
              if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then w (2 ^ (r : ℕ) * 4 ^ k * n1) else 0‖
          ≤ 1 * ‖∑ k ∈ Finset.range (Nat.log2 N + 1),
              if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then w (2 ^ (r : ℕ) * 4 ^ k * n1) else 0‖ :=
            mul_le_mul_of_nonneg_right (heps n1) (norm_nonneg _)
        _ = ‖∑ k ∈ Finset.range (Nat.log2 N + 1),
              if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then w (2 ^ (r : ℕ) * 4 ^ k * n1) else 0‖ :=
            one_mul _
        _ ≤ ∑ k ∈ Finset.range (Nat.log2 N + 1),
              ‖if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then w (2 ^ (r : ℕ) * 4 ^ k * n1) else 0‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (Nat.log2 N + 1),
              if 2 ^ (r : ℕ) * 4 ^ k * n1 ≤ N then ‖w (2 ^ (r : ℕ) * 4 ^ k * n1)‖ else 0 :=
            Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    · simp only [edgeFoldCoeff, F, hodd, ↓reduceIte, norm_zero, le_rfl]
  have hstep1 :
      (∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
        if IsSquare (n1 * n2) then
          ‖edgeFoldCoeff N r eps_rec w n1‖ * ‖edgeFoldCoeff N r eps_rec w n2‖
        else 0)
      ≤ ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
          if IsSquare (n1 * n2) then F n1 * F n2 else 0 := by
    calc (∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
            if IsSquare (n1 * n2) then
              ‖edgeFoldCoeff N r eps_rec w n1‖ * ‖edgeFoldCoeff N r eps_rec w n2‖
            else 0)
        ≤ ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
            if IsSquare (n1 * n2) then F n1 * F n2 else 0 := by
          refine Finset.sum_le_sum fun n1 _ => Finset.sum_le_sum fun n2 _ => ?_
          split_ifs
          · exact mul_le_mul (hF n1) (hF n2) (norm_nonneg _) (hF_nn n1)
          · exact le_rfl
      _ ≤ ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ Finset.Icc 1 N,
            if IsSquare (n1 * n2) then F n1 * F n2 else 0 :=
          Finset.sum_le_sum fun n1 _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n2 _ _ => by
              split_ifs
              · exact mul_nonneg (hF_nn n1) (hF_nn n2)
              · exact le_rfl
      _ ≤ ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
            if IsSquare (n1 * n2) then F n1 * F n2 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n1 _ _ =>
            Finset.sum_nonneg fun n2 _ => by
              split_ifs
              · exact mul_nonneg (hF_nn n1) (hF_nn n2)
              · exact le_rfl
  have hpt : ∀ n1 n2 : ℕ,
      (if IsSquare (n1 * n2) then F n1 * F n2 else 0) ≤
      if Odd n1 then
        ∑ k1 ∈ Finset.range (Nat.log2 N + 1),
          if 2 ^ (r : ℕ) * 4 ^ k1 * n1 ≤ N then
            if Odd n2 then
              ∑ k2 ∈ Finset.range (Nat.log2 N + 1),
                if 2 ^ (r : ℕ) * 4 ^ k2 * n2 ≤ N then
                  if IsSquare ((2 ^ (r : ℕ) * 4 ^ k1 * n1) * (2 ^ (r : ℕ) * 4 ^ k2 * n2))
                  then ‖w (2 ^ (r : ℕ) * 4 ^ k1 * n1)‖ * ‖w (2 ^ (r : ℕ) * 4 ^ k2 * n2)‖
                  else 0
                else 0
            else 0
          else 0
      else 0 := by
    intro n1 n2
    by_cases hodd1 : Odd n1
    · by_cases hodd2 : Odd n2
      · by_cases hsq : IsSquare (n1 * n2)
        · simp only [hodd1, hodd2, hsq, ↓reduceIte, F]
          rw [Finset.sum_mul]
          refine le_of_eq (Finset.sum_congr rfl fun k1 _ => ?_)
          by_cases hk1 : 2 ^ (r : ℕ) * 4 ^ k1 * n1 ≤ N
          · simp only [hk1, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k2 _ => ?_
            by_cases hk2 : 2 ^ (r : ℕ) * 4 ^ k2 * n2 ≤ N
            · have hsq' : IsSquare ((2 ^ (r : ℕ) * 4 ^ k1 * n1) * (2 ^ (r : ℕ) * 4 ^ k2 * n2)) := by
                rcases hsq with ⟨t, ht⟩
                refine ⟨2 ^ (r : ℕ) * 2 ^ k1 * 2 ^ k2 * t, ?_⟩
                have h4k1 : (4 : ℕ) ^ k1 = 2 ^ k1 * 2 ^ k1 := by rw [← mul_pow]; norm_num
                have h4k2 : (4 : ℕ) ^ k2 = 2 ^ k2 * 2 ^ k2 := by rw [← mul_pow]; norm_num
                calc (2 ^ (r : ℕ) * 4 ^ k1 * n1) * (2 ^ (r : ℕ) * 4 ^ k2 * n2)
                    = (2 ^ (r : ℕ) * 2 ^ (r : ℕ)) * (4 ^ k1 * 4 ^ k2) * (n1 * n2) := by ring
                  _ = (2 ^ (r : ℕ) * 2 ^ (r : ℕ)) * ((2 ^ k1 * 2 ^ k1) * (2 ^ k2 * 2 ^ k2)) *
                        (t * t) := by rw [h4k1, h4k2, ht]
                  _ = (2 ^ (r : ℕ) * 2 ^ k1 * 2 ^ k2 * t) *
                        (2 ^ (r : ℕ) * 2 ^ k1 * 2 ^ k2 * t) := by ring
              simp only [hk2, hsq', ↓reduceIte]
            · simp only [hk2, ↓reduceIte, mul_zero]
          · simp only [hk1, ↓reduceIte, zero_mul]
        · simp only [hodd1, hodd2, hsq, ↓reduceIte]
          refine Finset.sum_nonneg fun k1 _ => ?_
          split_ifs
          · refine Finset.sum_nonneg fun k2 _ => ?_
            split_ifs <;> positivity
          · exact le_rfl
      · simp only [hodd1, hodd2, ↓reduceIte, F, mul_zero]
        split_ifs <;> simp
    · simp only [hodd1, ↓reduceIte, F, zero_mul]
      split_ifs <;> rfl
  have hstep2 :
      (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        if IsSquare (n1 * n2) then F n1 * F n2 else 0)
      ≤ ∑ m1 ∈ (Finset.Icc 1 N).filter (fun m => m.factorization 2 % 2 = (r : ℕ)),
          ∑ m2 ∈ (Finset.Icc 1 N).filter (fun m => m.factorization 2 % 2 = (r : ℕ)),
            if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0 := by
    refine (Finset.sum_le_sum fun n1 _ => Finset.sum_le_sum fun n2 _ => hpt n1 n2).trans_eq ?_
    have hinner_eq : ∀ n1 : ℕ,
        (∑ n2 ∈ Finset.Icc 1 N,
          if Odd n1 then
            ∑ k1 ∈ Finset.range (Nat.log2 N + 1),
              if 2 ^ (r : ℕ) * 4 ^ k1 * n1 ≤ N then
                if Odd n2 then
                  ∑ k2 ∈ Finset.range (Nat.log2 N + 1),
                    if 2 ^ (r : ℕ) * 4 ^ k2 * n2 ≤ N then
                      if IsSquare ((2 ^ (r : ℕ) * 4 ^ k1 * n1) * (2 ^ (r : ℕ) * 4 ^ k2 * n2))
                      then ‖w (2 ^ (r : ℕ) * 4 ^ k1 * n1)‖ * ‖w (2 ^ (r : ℕ) * 4 ^ k2 * n2)‖
                      else 0
                    else 0
                else 0
              else 0
          else 0) =
        if Odd n1 then
          ∑ k1 ∈ Finset.range (Nat.log2 N + 1),
            if 2 ^ (r : ℕ) * 4 ^ k1 * n1 ≤ N then
              ∑ m2 ∈ (Finset.Icc 1 N).filter (fun m => m.factorization 2 % 2 = (r : ℕ)),
                if IsSquare ((2 ^ (r : ℕ) * 4 ^ k1 * n1) * m2)
                then ‖w (2 ^ (r : ℕ) * 4 ^ k1 * n1)‖ * ‖w m2‖ else 0
            else 0
        else 0 := by
      intro n1
      by_cases hodd1 : Odd n1
      · simp only [hodd1, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        by_cases hk1 : 2 ^ (r : ℕ) * 4 ^ k1 * n1 ≤ N
        · simp only [hk1, ↓reduceIte]
          exact (sum_filter_v2_parity_gen r (fun m2 =>
            if IsSquare ((2 ^ (r : ℕ) * 4 ^ k1 * n1) * m2)
            then ‖w (2 ^ (r : ℕ) * 4 ^ k1 * n1)‖ * ‖w m2‖ else 0)).symm
        · simp only [hk1, ↓reduceIte, Finset.sum_const_zero]
      · simp only [hodd1, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun n1 _ => hinner_eq n1]
    exact (sum_filter_v2_parity_gen r (fun m1 =>
      ∑ m2 ∈ (Finset.Icc 1 N).filter (fun m => m.factorization 2 % 2 = (r : ℕ)),
        if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0)).symm
  refine hstep1.trans (hstep2.trans ?_)
  calc ∑ m1 ∈ (Finset.Icc 1 N).filter (fun m => m.factorization 2 % 2 = (r : ℕ)),
        ∑ m2 ∈ (Finset.Icc 1 N).filter (fun m => m.factorization 2 % 2 = (r : ℕ)),
          (if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0)
      ≤ ∑ m1 ∈ (Finset.Icc 1 N).filter (fun m => m.factorization 2 % 2 = (r : ℕ)),
          ∑ m2 ∈ Finset.Icc 1 N,
            (if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0) :=
        Finset.sum_le_sum fun m1 _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m2 _ _ => by
            split_ifs <;> positivity
    _ ≤ ∑ m1 ∈ Finset.Icc 1 N, ∑ m2 ∈ Finset.Icc 1 N,
          (if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m1 _ _ =>
          Finset.sum_nonneg fun m2 _ => by split_ifs <;> positivity

/-!
### I.4 Interfaces `ClassV2JacobiDecomp` / `HB95SieveHyp` (copie `GzEdgeSquare` §4) -/

/-- Interface exacte fournie par `EdgeKronecker` pour une classe `j : Fin 6` :
le facteur de réciprocité `eps_rec` ne dépend que de la classe `j` (pas de `d0`). -/
structure ClassV2JacobiDecomp [DecidablePred (Squarefree : ℕ → Prop)]
    (classSupport : ℝ → Finset ℕ) (classCharTerm : ℕ → ℕ → ℂ) where
  support_subset : ∀ X : ℝ, 3 ≤ X →
    classSupport X ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => Odd d ∧ Squarefree d)
  eps_rec : ℕ → ℂ
  eps_rec_norm_le : ∀ n1 : ℕ, ‖eps_rec n1‖ ≤ 1
  rec_odd : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ n1 : ℕ, Odd n1 →
    classCharTerm d0 n1 = eps_rec n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)
  mul_four_pow : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ k n1 : ℕ, Odd n1 →
    classCharTerm d0 (4 ^ k * n1) = classCharTerm d0 n1
  mul_two_four_pow : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ k n1 : ℕ, Odd n1 →
    classCharTerm d0 (2 * 4 ^ k * n1) = classCharTerm d0 2 * classCharTerm d0 n1
  norm_two_le : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ‖classCharTerm d0 2‖ ≤ 1

/-- Signature de `hb95_sieve` (forme déjà prouvée dans `GZLem42` / `GzEdgeHb95Adapter`). -/
abbrev HB95SieveHyp [DecidablePred (Squarefree : ℕ → Prop)] [DecidablePred (IsSquare : ℕ → Prop)] :
    Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ C > 0, ∀ (M N : ℕ) (b : ℕ → ℂ),
    (∑ d ∈ (Finset.Icc 1 M).filter (fun d => Odd d ∧ Squarefree d),
      ‖∑ n ∈ (Finset.Icc 1 N).filter Odd, b n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2)
    ≤ C * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
      ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
        if IsSquare (n1 * n2) then ‖b n1‖ * ‖b n2‖ else 0

private lemma log_le_inv_mul_rpow_aux {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    Real.log X ≤ (1 / ε) * X ^ ε := by
  have hXpos : 0 < X := by linarith
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos ε)
  rw [Real.log_rpow hXpos] at hlog
  have h1 : ε * Real.log X ≤ X ^ ε := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos one_pos hε).le
  have hlhs : (1 / ε) * (ε * Real.log X) = Real.log X := by
    rw [← mul_assoc, one_div_mul_cancel hε.ne', one_mul]
  linarith

/-!
### I.5 Coeur analytique `edge_square` generalise (plis F12 et impair) -/

/-- Cœur analytique `edge_square` GENERIQUE : pli `4^k` quelconque `bgen`
    produisant la borne ponctuelle `hfold_point` et le controle des paires
    carrees `hfold_pairs`. Cas `F12` : `bgen N r w = edgeFoldCoeff N r eps w`;
    cas `F3-F6` : `bgen N 0 w n1 = w n1 * eps n1`, `bgen N 1 = 0`. -/
theorem edge_square_interval_core_gen
    [DecidablePred (Squarefree : ℕ → Prop)]
    [DecidablePred (IsSquare : ℕ → Prop)]
    {classSupport : ℝ → Finset ℕ} {classCharTerm : ℕ → ℕ → ℂ}
    (hsupp : ∀ X : ℝ, 3 ≤ X →
      classSupport X ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => Odd d ∧ Squarefree d))
    (bgen : ℕ → Fin 2 → (ℕ → ℂ) → ℕ → ℂ)
    (hfold_point : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X,
      ∀ (N : ℕ) (w : ℕ → ℂ),
      ‖∑ n ∈ Finset.Icc 1 N, w n * classCharTerm d0 n‖ ^ 2 ≤
        2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
              bgen N 0 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2 +
        2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
              bgen N 1 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2)
    (hfold_pairs : ∀ (N : ℕ) (r : Fin 2) (w : ℕ → ℂ),
      (∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
        if IsSquare (n1 * n2) then ‖bgen N r w n1‖ * ‖bgen N r w n2‖ else 0)
      ≤ ∑ m1 ∈ Finset.Icc 1 N, ∑ m2 ∈ Finset.Icc 1 N,
          if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0)
    (hHB : HB95SieveHyp)
    {gzUExp Bw C_H : ℝ} (hUExp : (1 : ℝ) / 50 < gzUExp) (_hBw : 0 ≤ Bw) (hCH : 0 < C_H) :
    ∃ C > 0, ∀ (X Y : ℝ) (w : ℕ → ℂ) (A B : ℕ),
      3 ≤ X → 10 ≤ Y → Y ≤ X →
      1 ≤ A → A ≤ B → B ≤ ⌊Y⌋₊ →
      ((B - A + 1 : ℕ) : ℝ) ≤ C_H * (Y / X ^ gzUExp) →
      (∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, n ∉ Finset.Icc A B → w n = 0) →
      (∀ n ∈ Finset.Icc A B, ‖w n‖ ≤ Bw) →
      (∑ d0 ∈ classSupport X, ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * classCharTerm d0 n‖ ^ 2) ≤
        C * X ^ ((1 : ℝ) - 1 / 50) * Y := by
  set ε : ℝ := (gzUExp - 1 / 50) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C_HB, hCHB, hSieve⟩ := hHB ε hε
  set Bw' : ℝ := max Bw 1
  have hBw'_pos : 0 < Bw' := lt_of_lt_of_le zero_lt_one (le_max_right Bw 1)
  have hBw_le : Bw ≤ Bw' := le_max_left Bw 1
  refine ⟨4 * C_HB * Bw' ^ 2 * (2 * C_H * (3 + 2 / ε)), by positivity,
    fun X Y w A B hX hY hYX hA hAB hBN hH_le hsupp_w hnorm_w => ?_⟩
  set M : ℕ := ⌊X⌋₊
  set N : ℕ := ⌊Y⌋₊
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := by linarith
  have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hN_le_Y : (N : ℝ) ≤ Y := Nat.floor_le hYpos.le
  have hB1 : 1 ≤ B := le_trans hA hAB
  have hN1 : 1 ≤ N := le_trans hB1 hBN
  have hpoint : ∀ d0 ∈ classSupport X,
      ‖∑ n ∈ Finset.Icc 1 N, w n * classCharTerm d0 n‖ ^ 2 ≤
      2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
            bgen N 0 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2 +
      2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
            bgen N 1 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2 :=
    fun d0 hd0 => hfold_point X hX d0 hd0 N w
  have hsq_w :
      (∑ m1 ∈ Finset.Icc 1 N, ∑ m2 ∈ Finset.Icc 1 N,
        if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0) ≤
      Bw' ^ 2 * ((B - A + 1 : ℕ) : ℝ) * (3 + 2 * Real.log (B : ℝ)) := by
    have hsub : Finset.Icc A B ⊆ Finset.Icc 1 N := fun m hm => by
      simp only [Finset.mem_Icc] at hm ⊢; omega
    have hrest :
        (∑ m1 ∈ Finset.Icc 1 N, ∑ m2 ∈ Finset.Icc 1 N,
          if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0) =
        ∑ m1 ∈ Finset.Icc A B, ∑ m2 ∈ Finset.Icc A B,
          if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0 := by
      symm
      refine (Finset.sum_subset hsub fun m1 hm1 hm1not => ?_).trans ?_
      · refine Finset.sum_eq_zero fun m2 _ => ?_
        rw [hsupp_w m1 hm1 hm1not, norm_zero, zero_mul]
        split_ifs <;> rfl
      · refine Finset.sum_congr rfl fun m1 _ => ?_
        exact Finset.sum_subset hsub fun m2 hm2 hm2not => by
          rw [hsupp_w m2 hm2 hm2not, norm_zero, mul_zero]
          split_ifs <;> rfl
    rw [hrest]
    have hnorm_bound :
        (∑ m1 ∈ Finset.Icc A B, ∑ m2 ∈ Finset.Icc A B,
          if IsSquare (m1 * m2) then ‖w m1‖ * ‖w m2‖ else 0) ≤
        Bw' ^ 2 * ∑ m1 ∈ Finset.Icc A B, ∑ m2 ∈ Finset.Icc A B,
          if IsSquare (m1 * m2) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m1 hm1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m2 hm2 => ?_
      split_ifs
      · have h1 : ‖w m1‖ ≤ Bw' := (hnorm_w m1 hm1).trans hBw_le
        have h2 : ‖w m2‖ ≤ Bw' := (hnorm_w m2 hm2).trans hBw_le
        calc ‖w m1‖ * ‖w m2‖ ≤ Bw' * Bw' := mul_le_mul h1 h2 (norm_nonneg _) hBw'_pos.le
          _ = Bw' ^ 2 * 1 := by ring
      · simp
    exact hnorm_bound.trans (by
      have := mul_le_mul_of_nonneg_left (card_square_pairs_Icc_le hA hAB) (sq_nonneg Bw')
      linarith)
  have hsieve_r : ∀ r : Fin 2,
      (∑ d0 ∈ classSupport X,
        ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
          bgen N r w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2) ≤
      C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
        (Bw' ^ 2 * ((B - A + 1 : ℕ) : ℝ) * (3 + 2 * Real.log (B : ℝ))) := by
    intro r
    have hsub_supp := hsupp X hX
    calc (∑ d0 ∈ classSupport X,
            ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
              bgen N r w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2)
        ≤ ∑ d0 ∈ (Finset.Icc 1 M).filter (fun d => Odd d ∧ Squarefree d),
            ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
              bgen N r w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ => sq_nonneg _
      _ ≤ C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
              if IsSquare (n1 * n2) then
                ‖bgen N r w n1‖ * ‖bgen N r w n2‖
              else 0 := hSieve M N (bgen N r w)
      _ ≤ C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (Bw' ^ 2 * ((B - A + 1 : ℕ) : ℝ) * (3 + 2 * Real.log (B : ℝ))) :=
          mul_le_mul_of_nonneg_left
            ((hfold_pairs N r w).trans hsq_w)
            (by positivity)
  have hsum_all :
      (∑ d0 ∈ classSupport X, ‖∑ n ∈ Finset.Icc 1 N, w n * classCharTerm d0 n‖ ^ 2) ≤
      4 * C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
        (Bw' ^ 2 * ((B - A + 1 : ℕ) : ℝ) * (3 + 2 * Real.log (B : ℝ))) := by
    have h0 := hsieve_r 0
    have h1 := hsieve_r 1
    calc (∑ d0 ∈ classSupport X, ‖∑ n ∈ Finset.Icc 1 N, w n * classCharTerm d0 n‖ ^ 2)
        ≤ ∑ d0 ∈ classSupport X,
            (2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
                  bgen N 0 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2 +
             2 * ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
                  bgen N 1 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2) :=
          Finset.sum_le_sum hpoint
      _ = 2 * (∑ d0 ∈ classSupport X,
            ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd, bgen N 0 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2) +
          2 * (∑ d0 ∈ classSupport X,
            ‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd, bgen N 1 w n1 * (jacobiSym (n1 : ℤ) d0 : ℂ)‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (Bw' ^ 2 * ((B - A + 1 : ℕ) : ℝ) * (3 + 2 * Real.log (B : ℝ))) := by linarith
  have hMN_pow : ((M : ℝ) * (N : ℝ)) ^ ε ≤ X ^ (2 * ε) := by
    have hMN : (M : ℝ) * (N : ℝ) ≤ X * X :=
      mul_le_mul hM_le_X (hN_le_Y.trans hYX) (Nat.cast_nonneg N) hXpos.le
    calc ((M : ℝ) * (N : ℝ)) ^ ε ≤ (X * X) ^ ε :=
          Real.rpow_le_rpow (by positivity) hMN hε.le
      _ = X ^ ε * X ^ ε := Real.mul_rpow hXpos.le hXpos.le
      _ = X ^ (2 * ε) := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have hMN_add : (M : ℝ) + (N : ℝ) ≤ 2 * X := by linarith
  have hlogB : 3 + 2 * Real.log (B : ℝ) ≤ (3 + 2 / ε) * X ^ ε := by
    have hBX : (B : ℝ) ≤ X := le_trans (by exact_mod_cast hBN) (hN_le_Y.trans hYX)
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : Real.log (B : ℝ) ≤ Real.log X := Real.log_le_log hBpos hBX
    have h2 : Real.log X ≤ (1 / ε) * X ^ ε := log_le_inv_mul_rpow_aux hε (by linarith)
    have h3 : 1 ≤ X ^ ε := Real.one_le_rpow (by linarith) hε.le
    calc 3 + 2 * Real.log (B : ℝ) ≤ 3 + 2 * ((1 / ε) * X ^ ε) := by linarith
      _ ≤ 3 * X ^ ε + 2 * ((1 / ε) * X ^ ε) := by linarith
      _ = (3 + 2 / ε) * X ^ ε := by ring
  have hlogB_nn : 0 ≤ 3 + 2 * Real.log (B : ℝ) := by
    have hB1_R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    linarith [Real.log_nonneg hB1_R]
  have hXcomb : X ^ (2 * ε) * X * (Y / X ^ gzUExp) * X ^ ε = X ^ (1 + 3 * ε - gzUExp) * Y := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
    have hpow : X ^ (2 * ε) * X ^ (1 : ℝ) * X ^ (-gzUExp) * X ^ ε = X ^ (1 + 3 * ε - gzUExp) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      congr 1; ring
    calc X ^ (2 * ε) * X * (Y * X ^ (-gzUExp)) * X ^ ε
        = (X ^ (2 * ε) * X ^ (1 : ℝ) * X ^ (-gzUExp) * X ^ ε) * Y := by
            rw [Real.rpow_one]; ring
      _ = X ^ (1 + 3 * ε - gzUExp) * Y := by rw [hpow]
  have hXexp : X ^ (1 + 3 * ε - gzUExp) ≤ X ^ ((1 : ℝ) - 1 / 50) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [ε]; linarith)
  refine hsum_all.trans ?_
  calc 4 * C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
        (Bw' ^ 2 * ((B - A + 1 : ℕ) : ℝ) * (3 + 2 * Real.log (B : ℝ)))
      ≤ 4 * C_HB * X ^ (2 * ε) * (2 * X) *
        (Bw' ^ 2 * (C_H * (Y / X ^ gzUExp)) * ((3 + 2 / ε) * X ^ ε)) := by
        gcongr
    _ = (4 * C_HB * Bw' ^ 2 * (2 * C_H * (3 + 2 / ε))) *
        (X ^ (2 * ε) * X * (Y / X ^ gzUExp) * X ^ ε) := by ring
    _ = (4 * C_HB * Bw' ^ 2 * (2 * C_H * (3 + 2 / ε))) * (X ^ (1 + 3 * ε - gzUExp) * Y) := by
        rw [hXcomb]
    _ ≤ (4 * C_HB * Bw' ^ 2 * (2 * C_H * (3 + 2 / ε))) * (X ^ ((1 : ℝ) - 1 / 50) * Y) := by
        gcongr
    _ = 4 * C_HB * Bw' ^ 2 * (2 * C_H * (3 + 2 / ε)) * X ^ ((1 : ℝ) - 1 / 50) * Y := by ring

/-- Cœur analytique `edge_square` sur un intervalle `Icc A B ⊆ Icc 1 ⌊Y⌋₊` de longueur
`≤ C_H * Y / X^gzUExp` (avec `1/50 < gzUExp`, en particulier `gzUExp = 1/25`).
Signature verbatim `GzEdgeSquare.edge_square_interval_core`. -/
theorem edge_square_interval_core
    [DecidablePred (Squarefree : ℕ → Prop)]
    [DecidablePred (IsSquare : ℕ → Prop)]
    {classSupport : ℝ → Finset ℕ} {classCharTerm : ℕ → ℕ → ℂ}
    (hClass : ClassV2JacobiDecomp classSupport classCharTerm)
    (hHB : HB95SieveHyp)
    {gzUExp Bw C_H : ℝ} (hUExp : (1 : ℝ) / 50 < gzUExp) (_hBw : 0 ≤ Bw) (hCH : 0 < C_H) :
    ∃ C > 0, ∀ (X Y : ℝ) (w : ℕ → ℂ) (A B : ℕ),
      3 ≤ X → 10 ≤ Y → Y ≤ X →
      1 ≤ A → A ≤ B → B ≤ ⌊Y⌋₊ →
      ((B - A + 1 : ℕ) : ℝ) ≤ C_H * (Y / X ^ gzUExp) →
      (∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, n ∉ Finset.Icc A B → w n = 0) →
      (∀ n ∈ Finset.Icc A B, ‖w n‖ ≤ Bw) →
      (∑ d0 ∈ classSupport X, ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * classCharTerm d0 n‖ ^ 2) ≤
        C * X ^ ((1 : ℝ) - 1 / 50) * Y :=
  edge_square_interval_core_gen hClass.support_subset
    (fun N r w => edgeFoldCoeff N r hClass.eps_rec w)
    (fun X hX d0 hd0 _N w => edge_decomp_fold w d0 (classCharTerm d0) hClass.eps_rec
      (hClass.rec_odd X hX d0 hd0) (hClass.mul_four_pow X hX d0 hd0)
      (hClass.mul_two_four_pow X hX d0 hd0) (hClass.norm_two_le X hX d0 hd0))
    (fun N r w => edge_fold_square_pairs_le r hClass.eps_rec w hClass.eps_rec_norm_le)
    hHB hUExp _hBw hCH

/-- Variante "pli impair direct" pour les classes a module pair (F3-F6) :
`classCharTerm d0 n` vaut `eps n * J(n|d0)` pour `n` impair et `0` pour `n`
pair — le repli `4^k` est alors trivial (les termes pairs sont deja nuls). -/
theorem edge_square_interval_core_odd
    [DecidablePred (Squarefree : ℕ → Prop)]
    [DecidablePred (IsSquare : ℕ → Prop)]
    {classSupport : ℝ → Finset ℕ} {classCharTerm : ℕ → ℕ → ℂ} {eps : ℕ → ℂ}
    (hsupp : ∀ X : ℝ, 3 ≤ X →
      classSupport X ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => Odd d ∧ Squarefree d))
    (heps : ∀ n : ℕ, ‖eps n‖ ≤ 1)
    (hodd : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ n : ℕ,
      classCharTerm d0 n = if Odd n then eps n * (jacobiSym (n : ℤ) d0 : ℂ) else 0)
    (hHB : HB95SieveHyp)
    {gzUExp Bw C_H : ℝ} (hUExp : (1 : ℝ) / 50 < gzUExp) (_hBw : 0 ≤ Bw) (hCH : 0 < C_H) :
    ∃ C > 0, ∀ (X Y : ℝ) (w : ℕ → ℂ) (A B : ℕ),
      3 ≤ X → 10 ≤ Y → Y ≤ X →
      1 ≤ A → A ≤ B → B ≤ ⌊Y⌋₊ →
      ((B - A + 1 : ℕ) : ℝ) ≤ C_H * (Y / X ^ gzUExp) →
      (∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, n ∉ Finset.Icc A B → w n = 0) →
      (∀ n ∈ Finset.Icc A B, ‖w n‖ ≤ Bw) →
      (∑ d0 ∈ classSupport X, ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * classCharTerm d0 n‖ ^ 2) ≤
        C * X ^ ((1 : ℝ) - 1 / 50) * Y := by
  -- `bgen` est independant de `r` : le pli impair produit le MEME coefficient
  -- `w n1 * eps n1` pour les deux parites de `v2` (le terme pair etant nul).
  refine edge_square_interval_core_gen hsupp
    (fun N _r w n1 => w n1 * eps n1) ?_ ?_ hHB hUExp _hBw hCH
  · intro X hX d0 hd0 N w
    have hsum : (∑ n ∈ Finset.Icc 1 N, w n * classCharTerm d0 n) =
        ∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
          (w n1 * eps n1) * (jacobiSym (n1 : ℤ) d0 : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hodd X hX d0 hd0 n]
      by_cases hn : Odd n <;> simp only [hn, ↓reduceIte] <;> ring
    rw [hsum]
    -- but : `‖S‖² ≤ 2‖S‖² + 2‖S‖²` (les deux plis sont identiques)
    have hS := sq_nonneg (‖∑ n1 ∈ (Finset.Icc 1 N).filter Odd,
      (w n1 * eps n1) * (jacobiSym (n1 : ℤ) d0 : ℂ)‖)
    linarith
  · intro N _r w
    -- `‖w n * eps n‖ ≤ ‖w n‖` terme a terme, puis sous-ensembles de paires.
    calc (∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
          if IsSquare (n1 * n2) then ‖w n1 * eps n1‖ * ‖w n2 * eps n2‖ else 0)
        ≤ ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ Finset.Icc 1 N,
          if IsSquare (n1 * n2) then ‖w n1‖ * ‖w n2‖ else 0 := by
          refine Finset.sum_le_sum fun n1 _ => ?_
          have h1' : ‖w n1 * eps n1‖ ≤ ‖w n1‖ := by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left (heps n1) (norm_nonneg _)).trans_eq (mul_one _)
          calc (∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
              if IsSquare (n1 * n2) then ‖w n1 * eps n1‖ * ‖w n2 * eps n2‖ else 0)
              ≤ ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
                if IsSquare (n1 * n2) then ‖w n1‖ * ‖w n2‖ else 0 := by
                refine Finset.sum_le_sum fun n2 _ => ?_
                split_ifs
                · have h2' : ‖w n2 * eps n2‖ ≤ ‖w n2‖ := by
                    rw [norm_mul]
                    exact (mul_le_mul_of_nonneg_left (heps n2) (norm_nonneg _)).trans_eq
                      (mul_one _)
                  exact mul_le_mul h1' h2' (norm_nonneg _) (norm_nonneg _)
                · exact le_rfl
            _ ≤ ∑ n2 ∈ Finset.Icc 1 N,
                if IsSquare (n1 * n2) then ‖w n1‖ * ‖w n2‖ else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun n2 _ _ => by split_ifs <;> positivity
      _ ≤ ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
          if IsSquare (n1 * n2) then ‖w n1‖ * ‖w n2‖ else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun n1 _ _ => Finset.sum_nonneg fun n2 _ => by split_ifs <;> positivity

/-- Poids de bord `1 - Φ (n / Y)` (signature exacte de `edgeWeightOf`). -/
noncomputable def edgeWeight (φ : ℝ → ℝ) (Y : ℝ) : ℕ → ℂ :=
  fun n => (1 : ℂ) - (φ ((n : ℝ) / Y) : ℂ)

/-- Spécification bord-droit d'un lissage valide `validSmoothing U φ` :
`φ(u) = 1` sur `[0, 1 - 1/U]` et `|1 - φ(u)| ≤ 1` sur `[0, 1]`. -/
def RightEdgeSmoothing (U : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |1 - φ u| ≤ 1) ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 - 1 / U → φ u = 1)

/-- Enrobage bord-droit partage : a partir d'un coeur d'intervalle `hcore`
    (`Bw = 1`, `C_H = 2`) et d'un lissage `RightEdgeSmoothing`, la borne
    `C·X^{1-1/50}·Y`. Corps = copie `GzEdgeSquare.edge_square_right_edge`. -/
theorem edge_square_right_edge_of_core
    {classSupport : ℝ → Finset ℕ} {classCharTerm : ℕ → ℕ → ℂ}
    {gzUExp : ℝ} (hUExp : (1 : ℝ) / 50 < gzUExp)
    (hcore : ∃ C > 0, ∀ (X Y : ℝ) (w : ℕ → ℂ) (A B : ℕ),
      3 ≤ X → 10 ≤ Y → Y ≤ X →
      1 ≤ A → A ≤ B → B ≤ ⌊Y⌋₊ →
      ((B - A + 1 : ℕ) : ℝ) ≤ 2 * (Y / X ^ gzUExp) →
      (∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, n ∉ Finset.Icc A B → w n = 0) →
      (∀ n ∈ Finset.Icc A B, ‖w n‖ ≤ (1 : ℝ)) →
      (∑ d0 ∈ classSupport X, ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * classCharTerm d0 n‖ ^ 2) ≤
        C * X ^ ((1 : ℝ) - 1 / 50) * Y)
    (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ X : ℝ, 3 ≤ X → RightEdgeSmoothing (X ^ gzUExp) (Φ X)) :
    ∃ C > 0, ∀ X Y : ℝ, 3 ≤ X → 10 ≤ Y → X ^ gzUExp ≤ Y → Y ≤ X →
      (∑ d0 ∈ classSupport X,
        ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, edgeWeight (Φ X) Y n * classCharTerm d0 n‖ ^ 2) ≤
      C * X ^ ((1 : ℝ) - 1 / 50) * Y := by
  obtain ⟨C, hC, hcore⟩ := hcore
  refine ⟨C, hC, fun X Y hX hY hUY hYX => ?_⟩
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := by linarith
  have hU_pos : 0 < X ^ gzUExp := Real.rpow_pos_of_pos hXpos gzUExp
  have hU_ge1 : 1 ≤ X ^ gzUExp := Real.one_le_rpow (by linarith) (by linarith)
  have h1_sub_nn : 0 ≤ 1 - 1 / X ^ gzUExp := by
    have : 1 / X ^ gzUExp ≤ 1 := (div_le_one hU_pos).mpr hU_ge1
    linarith
  have hsm := hΦ X hX
  set A : ℕ := ⌊Y * (1 - 1 / X ^ gzUExp)⌋₊ + 1
  have hzero_lt : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, n < A → edgeWeight (Φ X) Y n = 0 := by
    intro n hn hlt
    have hle_fl : n ≤ ⌊Y * (1 - 1 / X ^ gzUExp)⌋₊ := by omega
    have hle_R : (n : ℝ) ≤ Y * (1 - 1 / X ^ gzUExp) :=
      (Nat.le_floor_iff (mul_nonneg hYpos.le h1_sub_nn)).mp hle_fl
    have hdiv_le : (n : ℝ) / Y ≤ 1 - 1 / X ^ gzUExp := by
      rw [div_le_iff₀ hYpos]; linarith
    have hφ1 : Φ X ((n : ℝ) / Y) = 1 := hsm.2 _ (by positivity) hdiv_le
    simp [edgeWeight, hφ1]
  by_cases hAN : A ≤ ⌊Y⌋₊
  · have hH_le : ((⌊Y⌋₊ - A + 1 : ℕ) : ℝ) ≤ 2 * (Y / X ^ gzUExp) := by
      have hN_le_Y : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hYpos.le
      have hfl_gt : Y * (1 - 1 / X ^ gzUExp) < (⌊Y * (1 - 1 / X ^ gzUExp)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hA_eq : (A : ℝ) = (⌊Y * (1 - 1 / X ^ gzUExp)⌋₊ : ℝ) + 1 := by simp [A]
      have hdiff_R : ((⌊Y⌋₊ - A + 1 : ℕ) : ℝ) + (A : ℝ) = (⌊Y⌋₊ : ℝ) + 1 := by
        exact_mod_cast (by omega : (⌊Y⌋₊ - A + 1) + A = ⌊Y⌋₊ + 1)
      have hYU_ge1 : 1 ≤ Y / X ^ gzUExp := (one_le_div hU_pos).mpr hUY
      have hYmul : Y * (1 - 1 / X ^ gzUExp) = Y - Y / X ^ gzUExp := by ring
      linarith
    refine hcore X Y (edgeWeight (Φ X) Y) A ⌊Y⌋₊ hX hY hYX (by omega) hAN le_rfl hH_le ?_ ?_
    · intro n hn hnot
      simp only [Finset.mem_Icc] at hn hnot
      exact hzero_lt n (Finset.mem_Icc.mpr hn) (by omega)
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hnY : (n : ℝ) ≤ Y := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hYpos.le)
      have hdiv1 : (n : ℝ) / Y ≤ 1 := (div_le_one hYpos).mpr hnY
      unfold edgeWeight
      rw [show (1 : ℂ) - (Φ X ((n : ℝ) / Y) : ℂ) = (((1 : ℝ) - Φ X ((n : ℝ) / Y) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      exact hsm.1 _ (by positivity) hdiv1
  · have hlhs0 :
        (∑ d0 ∈ classSupport X,
          ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, edgeWeight (Φ X) Y n * classCharTerm d0 n‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun d0 _ => ?_
      have h0 : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, edgeWeight (Φ X) Y n * classCharTerm d0 n) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have hlt : n < A := by have := (Finset.mem_Icc.mp hn).2; omega
          rw [hzero_lt n hn hlt, zero_mul]
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hlhs0]; positivity

/-- Théorème final `GZLem42.edge_square` (lissage bord-droit, sous l'hypothèse nécessaire `X^gzUExp ≤ Y`).
Signature verbatim `GzEdgeSquare.edge_square_right_edge`. -/
theorem edge_square_right_edge
    [DecidablePred (Squarefree : ℕ → Prop)]
    [DecidablePred (IsSquare : ℕ → Prop)]
    {classSupport : ℝ → Finset ℕ} {classCharTerm : ℕ → ℕ → ℂ}
    (hClass : ClassV2JacobiDecomp classSupport classCharTerm)
    (hHB : HB95SieveHyp)
    {gzUExp : ℝ} (hUExp : (1 : ℝ) / 50 < gzUExp)
    (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ X : ℝ, 3 ≤ X → RightEdgeSmoothing (X ^ gzUExp) (Φ X)) :
    ∃ C > 0, ∀ X Y : ℝ, 3 ≤ X → 10 ≤ Y → X ^ gzUExp ≤ Y → Y ≤ X →
      (∑ d0 ∈ classSupport X,
        ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, edgeWeight (Φ X) Y n * classCharTerm d0 n‖ ^ 2) ≤
      C * X ^ ((1 : ℝ) - 1 / 50) * Y :=
  edge_square_right_edge_of_core hUExp
    (edge_square_interval_core hClass hHB hUExp zero_le_one (by norm_num : (0 : ℝ) < 2)) Φ hΦ

/-- Variante bord-droit du pli impair direct (classes F3-F6). -/
theorem edge_square_right_edge_odd
    [DecidablePred (Squarefree : ℕ → Prop)]
    [DecidablePred (IsSquare : ℕ → Prop)]
    {classSupport : ℝ → Finset ℕ} {classCharTerm : ℕ → ℕ → ℂ} {eps : ℕ → ℂ}
    (hsupp : ∀ X : ℝ, 3 ≤ X →
      classSupport X ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => Odd d ∧ Squarefree d))
    (heps : ∀ n : ℕ, ‖eps n‖ ≤ 1)
    (hodd : ∀ (X : ℝ), 3 ≤ X → ∀ d0 ∈ classSupport X, ∀ n : ℕ,
      classCharTerm d0 n = if Odd n then eps n * (jacobiSym (n : ℤ) d0 : ℂ) else 0)
    (hHB : HB95SieveHyp)
    {gzUExp : ℝ} (hUExp : (1 : ℝ) / 50 < gzUExp)
    (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ X : ℝ, 3 ≤ X → RightEdgeSmoothing (X ^ gzUExp) (Φ X)) :
    ∃ C > 0, ∀ X Y : ℝ, 3 ≤ X → 10 ≤ Y → X ^ gzUExp ≤ Y → Y ≤ X →
      (∑ d0 ∈ classSupport X,
        ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, edgeWeight (Φ X) Y n * classCharTerm d0 n‖ ^ 2) ≤
      C * X ^ ((1 : ℝ) - 1 / 50) * Y :=
  edge_square_right_edge_of_core hUExp
    (edge_square_interval_core_odd hsupp heps hodd hHB hUExp zero_le_one (by norm_num : (0 : ℝ) < 2)) Φ hΦ

/-!
### I.6 Instanciation concrete sur les 6 classes -/

/-- `classSupport j X ⊆ [1, ⌊X⌋] ∩ {impair, sans carre}` pour les 6 classes. -/
lemma classSupport_subset_odd_sf [DecidablePred (Squarefree : ℕ → Prop)]
    (j : Fin 6) {X : ℝ} (hX : 0 ≤ X) :
    classSupport j X ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => Odd d ∧ Squarefree d) := by
  intro d0 hd0
  have h4 : ⌊X / 4⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by linarith)
  have h8 : ⌊X / 8⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by linarith)
  fin_cases j <;>
    (unfold classSupport at hd0;
     simp only [Finset.mem_filter, Finset.mem_Icc] at hd0 ⊢;
     refine ⟨⟨by omega, by omega⟩, ?_, hd0.2.2⟩;
     try exact hd0.2.1;
     try exact Nat.odd_iff.mpr (by omega))

/-- `classCharVal j` coincide avec `classCharValF12` pour `j.val < 2`. -/
lemma classCharVal_eq_F12 {j : Fin 6} (hj : j.val < 2) (d0 n : ℕ) :
    classCharVal j d0 n = classCharValF12 d0 n := by
  fin_cases j <;> first | rfl | exact absurd hj (by decide)

/-- `classCharVal j` coincide avec `classCharValF34` pour `j.val ∈ {2, 3}`. -/
lemma classCharVal_eq_F34 {j : Fin 6} (hj : j.val = 2 ∨ j.val = 3) (d0 n : ℕ) :
    classCharVal j d0 n = classCharValF34 d0 n := by
  fin_cases j <;> first | rfl | exact absurd hj (by decide)

/-- `classCharVal j` coincide avec `classCharValF5` pour `j.val = 4`. -/
lemma classCharVal_eq_F5 {j : Fin 6} (hj : j.val = 4) (d0 n : ℕ) :
    classCharVal j d0 n = classCharValF5 d0 n := by
  fin_cases j <;> first | rfl | exact absurd hj (by decide)

/-- `classCharVal j` coincide avec `classCharValF6` pour `j.val = 5`. -/
lemma classCharVal_eq_F6 {j : Fin 6} (hj : j.val = 5) (d0 n : ℕ) :
    classCharVal j d0 n = classCharValF6 d0 n := by
  fin_cases j <;> first | rfl | exact absurd hj (by decide)

/-- `χ_{d₀}(4) = 1` pour `d₀` impair (`J(4|d₀) = J(2|d₀)² = 1`). -/
lemma jacobiDirichletChar_four_eq_one {d0 : ℕ} [NeZero d0] (hodd : Odd d0) :
    jacobiDirichletChar d0 (4 : ZMod d0) = 1 := by
  have hcop2 : Nat.Coprime 2 d0 := Nat.coprime_two_left.mpr hodd
  have hja := jacobiDirichletChar_apply_int d0 (2 : ℤ)
  have hval : jacobiSym (2 : ℤ) d0 = 1 ∨ jacobiSym (2 : ℤ) d0 = -1 := by
    have h0 : jacobiSym (2 : ℤ) d0 ≠ 0 := by
      rw [ne_eq, jacobiSym.eq_zero_iff_not_coprime]
      push Not
      show Int.gcd ((2 : ℕ) : ℤ) (d0 : ℤ) = 1
      rw [Int.gcd_natCast_natCast]
      exact hcop2
    rcases jacobiSym.trichotomy (2 : ℤ) d0 with h | h | h
    · exact (h0 h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hχ2 : jacobiDirichletChar d0 (2 : ZMod d0) = (jacobiSym (2 : ℤ) d0 : ℂ) := by
    have hcast : (2 : ZMod d0) = ((2 : ℤ) : ZMod d0) := by norm_num
    rw [hcast, hja]
  have hχ2sq : (jacobiDirichletChar d0 (2 : ZMod d0)) ^ 2 = 1 := by
    rw [hχ2]; rcases hval with h | h <;> simp [h]
  have h4 : (4 : ZMod d0) = (2 : ZMod d0) ^ 2 := by
    have h4n : ((4 : ℕ) : ZMod d0) = ((2 : ℕ) : ZMod d0) ^ 2 := by
      rw [← Nat.cast_pow]; norm_num
    exact_mod_cast h4n
  rw [h4, map_pow, hχ2sq]

/-- **Decomposition de Kronecker concrete (F1/F2)** : `ClassV2JacobiDecomp`
    sur `classCharVal j` pour `j ∈ {0, 1}` (`χ = J(·|d₀)`, `eps_rec ≡ 1`). -/
noncomputable def concreteClassV2Decomp [DecidablePred (Squarefree : ℕ → Prop)]
    (j : Fin 6) (hj : j.val < 2) :
    ClassV2JacobiDecomp (classSupport j) (classCharVal j) where
  support_subset := fun X hX => classSupport_subset_odd_sf j (by linarith : (0 : ℝ) ≤ X)
  eps_rec := fun _ => 1
  eps_rec_norm_le := fun _ => by simp
  rec_odd := fun X hX d0 hd0 n1 _hn1 => by
    have hd0n : d0 ≠ 0 := classSupport_ne_zero hd0
    letI : NeZero d0 := ⟨hd0n⟩
    simp only [classCharVal_eq_F12 hj, classCharValF12_apply]
    rw [show (n1 : ZMod d0) = ((n1 : ℤ) : ZMod d0) by simp, jacobiDirichletChar_apply_int]
    simp
  mul_four_pow := fun X hX d0 hd0 k n1 _hn1 => by
    have hd0n : d0 ≠ 0 := classSupport_ne_zero hd0
    letI : NeZero d0 := ⟨hd0n⟩
    have hodd : Odd d0 :=
      (Finset.mem_filter.mp (classSupport_subset_odd_sf j (by linarith : (0 : ℝ) ≤ X) hd0)).2.1
    simp only [classCharVal_eq_F12 hj, classCharValF12_apply]
    push_cast
    rw [map_mul, map_pow, jacobiDirichletChar_four_eq_one hodd, one_pow, one_mul]
  mul_two_four_pow := fun X hX d0 hd0 k n1 _hn1 => by
    have hd0n : d0 ≠ 0 := classSupport_ne_zero hd0
    letI : NeZero d0 := ⟨hd0n⟩
    have hodd : Odd d0 :=
      (Finset.mem_filter.mp (classSupport_subset_odd_sf j (by linarith : (0 : ℝ) ≤ X) hd0)).2.1
    simp only [classCharVal_eq_F12 hj, classCharValF12_apply]
    push_cast
    rw [map_mul, map_mul, map_pow, jacobiDirichletChar_four_eq_one hodd, one_pow, mul_one]
  norm_two_le := fun X _hX d0 hd0 => by
    have hd0n : d0 ≠ 0 := classSupport_ne_zero hd0
    letI : NeZero d0 := ⟨hd0n⟩
    simp only [classCharVal_eq_F12 hj, classCharValF12_apply]
    exact DirichletCharacter.norm_le_one _ _

/-- Évaluation d'un `changeLevel` sur un élément qui est une unité :
    version élémentaire de `changeLevel_eq_cast_of_dvd` (copie `EdgeKronecker`). -/
theorem changeLevel_apply_isUnit' {n m : ℕ} (χ : DirichletCharacter ℂ n)
    (hm : n ∣ m) {x : ZMod m} (hx : IsUnit x) :
    (χ.changeLevel hm) x = χ (ZMod.castHom hm (ZMod n) x) := by
  rcases hx with ⟨u, rfl⟩
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ hm u, ZMod.castHom_apply]

/-- Pour `n` impair : `(ψ·J)(n) = ψ(n)·J(n|d₀)` aux niveaux `m₂·d₀`, `m₂ ∈ {4,8}`
    (cas coprime : `changeLevel` ; cas non-coprime : les deux membres sont nuls). -/
lemma changeLevel_mul_jacobi_odd {m2 d0 n : ℕ} [NeZero d0]
    (hm2 : m2 = 4 ∨ m2 = 8) (ψ : DirichletCharacter ℂ m2) (hn : Odd n) :
    ((ψ.changeLevel (dvd_mul_right m2 d0)) *
      ((jacobiDirichletChar d0).changeLevel (dvd_mul_left d0 m2)))
      (n : ZMod (m2 * d0)) =
    ψ (n : ZMod m2) * (jacobiSym (n : ℤ) d0 : ℂ) := by
  haveI : NeZero (m2 * d0) :=
    ⟨Nat.mul_ne_zero (by rcases hm2 with rfl | rfl <;> norm_num) (NeZero.ne d0)⟩
  rw [MulChar.mul_apply]
  by_cases hcop : Nat.Coprime n (m2 * d0)
  · have hu : IsUnit (n : ZMod (m2 * d0)) := (ZMod.isUnit_iff_coprime n (m2 * d0)).mpr hcop
    rw [changeLevel_apply_isUnit' ψ (dvd_mul_right m2 d0) hu,
      changeLevel_apply_isUnit' (jacobiDirichletChar d0) (dvd_mul_left d0 m2) hu,
      map_natCast (ZMod.castHom (dvd_mul_right m2 d0) (ZMod m2)) n,
      map_natCast (ZMod.castHom (dvd_mul_left d0 m2) (ZMod d0)) n,
      show (n : ZMod d0) = ((n : ℤ) : ZMod d0) by simp,
      jacobiDirichletChar_apply_int d0 (n : ℤ)]
  · have hnu : ¬ IsUnit (n : ZMod (m2 * d0)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu, MulChar.map_nonunit _ hnu, mul_zero]
    have hcop_m2 : Nat.Coprime n m2 := by
      rcases hm2 with rfl | rfl
      · simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (Nat.coprime_two_right.mpr hn).pow_right 2
      · simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using (Nat.coprime_two_right.mpr hn).pow_right 3
    have hncop_d0 : ¬ Nat.Coprime n d0 := fun hd =>
      hcop (Nat.coprime_mul_iff_right.mpr ⟨hcop_m2, hd⟩)
    have hj0 : jacobiSym (n : ℤ) d0 = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro h1gcd
      exact hncop_d0 (by simpa [Int.gcd_natCast_natCast] using h1gcd)
    simp [hj0]

/-- Pour `n` pair : `(ψ·J)(n) = 0` aux niveaux `m₂·d₀`, `m₂ ∈ {4,8}` (non-unite). -/
lemma changeLevel_mul_jacobi_even {m2 d0 n : ℕ} [NeZero d0]
    (hm2 : m2 = 4 ∨ m2 = 8) (ψ : DirichletCharacter ℂ m2) (hn : Even n) :
    ((ψ.changeLevel (dvd_mul_right m2 d0)) *
      ((jacobiDirichletChar d0).changeLevel (dvd_mul_left d0 m2)))
      (n : ZMod (m2 * d0)) = 0 := by
  haveI : NeZero (m2 * d0) :=
    ⟨Nat.mul_ne_zero (by rcases hm2 with rfl | rfl <;> norm_num) (NeZero.ne d0)⟩
  have hnu : ¬ IsUnit (n : ZMod (m2 * d0)) := by
    rw [ZMod.isUnit_iff_coprime]
    intro hc
    have h2m : 2 ∣ m2 := by rcases hm2 with rfl | rfl <;> norm_num
    have h2n : 2 ∣ n := even_iff_two_dvd.mp hn
    have h2d : 2 ∣ Nat.gcd n (m2 * d0) := Nat.dvd_gcd h2n (dvd_mul_of_dvd_left h2m d0)
    rw [hc.gcd_eq_one] at h2d; norm_num at h2d
  rw [MulChar.mul_apply, MulChar.map_nonunit _ hnu, zero_mul]

/-- Facteur `eps_rec` concret par classe pour le pli impair :
    `χ_{-4}` (j = 2, 3), `χ₈` (j = 4), `χ_{-8}` (j = 5). -/
noncomputable def oddPlieps (j : Fin 6) (n : ℕ) : ℂ :=
  match j.val with
  | 2 | 3 => chiNegFour (n : ZMod 4)
  | 4 => chiEight (n : ZMod 8)
  | 5 => chiNegEight (n : ZMod 8)
  | _ => 1

lemma oddPlieps_eq_negFour {j : Fin 6} (hj : j.val = 2 ∨ j.val = 3) (n : ℕ) :
    oddPlieps j n = chiNegFour (n : ZMod 4) := by
  fin_cases j <;> first | rfl | exact absurd hj (by decide)

lemma oddPlieps_eq_eight {j : Fin 6} (hj : j.val = 4) (n : ℕ) :
    oddPlieps j n = chiEight (n : ZMod 8) := by
  fin_cases j <;> first | rfl | exact absurd hj (by decide)

lemma oddPlieps_eq_negEight {j : Fin 6} (hj : j.val = 5) (n : ℕ) :
    oddPlieps j n = chiNegEight (n : ZMod 8) := by
  fin_cases j <;> first | rfl | exact absurd hj (by decide)

lemma oddPlieps_norm_le (j : Fin 6) (n : ℕ) : ‖oddPlieps j n‖ ≤ 1 := by
  fin_cases j <;>
    (unfold oddPlieps;
     first | exact DirichletCharacter.norm_le_one _ _ | exact norm_one.le)

/-- Pli impair concret pour `j ∈ {2, 3}` (F34, `ψ = χ_{-4}`, niveau `4·d₀`). -/
lemma classCharVal_odd_fold_F34 {j : Fin 6} (hj : j.val = 2 ∨ j.val = 3)
    {X : ℝ} {d0 : ℕ} (hd : d0 ∈ classSupport j X) (n : ℕ) :
    classCharVal j d0 n =
      if Odd n then oddPlieps j n * (jacobiSym (n : ℤ) d0 : ℂ) else 0 := by
  have hd0n : d0 ≠ 0 := classSupport_ne_zero hd
  letI : NeZero d0 := ⟨hd0n⟩
  rw [classCharVal_eq_F34 hj, classCharValF34_apply, oddPlieps_eq_negFour hj]
  by_cases hn : Odd n
  · rw [ite_eq_left hn]
    exact changeLevel_mul_jacobi_odd (Or.inl rfl) chiNegFour hn
  · rw [ite_eq_right hn]
    exact changeLevel_mul_jacobi_even (Or.inl rfl) chiNegFour (Nat.not_odd_iff_even.mp hn)

/-- Pli impair concret pour `j = 4` (F5, `ψ = χ₈`, niveau `8·d₀`). -/
lemma classCharVal_odd_fold_F5 {j : Fin 6} (hj : j.val = 4)
    {X : ℝ} {d0 : ℕ} (hd : d0 ∈ classSupport j X) (n : ℕ) :
    classCharVal j d0 n =
      if Odd n then oddPlieps j n * (jacobiSym (n : ℤ) d0 : ℂ) else 0 := by
  have hd0n : d0 ≠ 0 := classSupport_ne_zero hd
  letI : NeZero d0 := ⟨hd0n⟩
  rw [classCharVal_eq_F5 hj, classCharValF5_apply, oddPlieps_eq_eight hj]
  by_cases hn : Odd n
  · rw [ite_eq_left hn]
    exact changeLevel_mul_jacobi_odd (Or.inr rfl) chiEight hn
  · rw [ite_eq_right hn]
    exact changeLevel_mul_jacobi_even (Or.inr rfl) chiEight (Nat.not_odd_iff_even.mp hn)

/-- Pli impair concret pour `j = 5` (F6, `ψ = χ_{-8}`, niveau `8·d₀`). -/
lemma classCharVal_odd_fold_F6 {j : Fin 6} (hj : j.val = 5)
    {X : ℝ} {d0 : ℕ} (hd : d0 ∈ classSupport j X) (n : ℕ) :
    classCharVal j d0 n =
      if Odd n then oddPlieps j n * (jacobiSym (n : ℤ) d0 : ℂ) else 0 := by
  have hd0n : d0 ≠ 0 := classSupport_ne_zero hd
  letI : NeZero d0 := ⟨hd0n⟩
  rw [classCharVal_eq_F6 hj, classCharValF6_apply, oddPlieps_eq_negEight hj]
  by_cases hn : Odd n
  · rw [ite_eq_left hn]
    exact changeLevel_mul_jacobi_odd (Or.inr rfl) chiNegEight hn
  · rw [ite_eq_right hn]
    exact changeLevel_mul_jacobi_even (Or.inr rfl) chiNegEight (Nat.not_odd_iff_even.mp hn)

/-- `gzPhiU` est un lissage bord-droit a l'echelle `X^{1/25}` pour `X ≥ 3`. -/
lemma gzPhiU_right_edge_smoothing (X : ℝ) (hX : 3 ≤ X) :
    RightEdgeSmoothing (X ^ (1 / 25 : ℝ)) (gzPhiU (X ^ (1 / 25 : ℝ))) := by
  have hU : (0 : ℝ) < X ^ (1 / 25 : ℝ) := by positivity
  constructor
  · intro u hu0 hu1
    unfold gzPhiU
    by_cases hu : u ≤ 1 - 1 / X ^ (1 / 25 : ℝ)
    · rw [ite_eq_left hu]; simp
    · rw [ite_eq_right hu]
      push Not at hu
      have h1u : (0 : ℝ) ≤ 1 - u := by linarith
      have hnn : (0 : ℝ) ≤ X ^ (1 / 25 : ℝ) * (1 - u) := mul_nonneg hU.le h1u
      have hUt : X ^ (1 / 25 : ℝ) * (1 - u) ≤ 1 := by
        have hlt : (1 - u) < 1 / X ^ (1 / 25 : ℝ) := by linarith
        calc X ^ (1 / 25 : ℝ) * (1 - u)
            ≤ X ^ (1 / 25 : ℝ) * (1 / X ^ (1 / 25 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlt.le hU.le
          _ = 1 := by rw [mul_one_div, div_self hU.ne']
      have hmax : max (0 : ℝ) (X ^ (1 / 25 : ℝ) * (1 - u)) = X ^ (1 / 25 : ℝ) * (1 - u) :=
        max_eq_right hnn
      rw [hmax, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - X ^ (1 / 25 : ℝ) * (1 - u))]
      linarith
  · intro u _hu0 huU
    unfold gzPhiU
    rw [ite_eq_left huU]

/-- Conversion `classEVal` <-> `edgeWeight` : `classEVal j d0 (gzPhiU U) Y` est la
    somme `∑ edgeWeight (gzPhiU U) Y n * classCharVal j d0 n` (a commutation pres). -/
lemma classEVal_eq_edgeWeight (j : Fin 6) (d0 : ℕ) (U Y : ℝ) :
    classEVal j d0 (gzPhiU U) Y =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        edgeWeight (gzPhiU U) Y n * classCharVal j d0 n := by
  unfold classEVal classWTermOf edgeWeight
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm (classCharVal j d0 n) _]

/-- Borne `edge_square` par classe : via `concreteClassV2Decomp` (j ∈ {0,1}) ou le
    pli impair direct (j ≥ 2), sous `HB95SieveHyp` seul. -/
theorem edge_square_class_bound (j : Fin 6)
    [DecidablePred (Squarefree : ℕ → Prop)] [DecidablePred (IsSquare : ℕ → Prop)]
    (hb95 : HB95SieveHyp) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
        ∑ d0 ∈ classSupport j X,
          ‖classEVal j d0 (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ^ 2
        ≤ C1 * X ^ (49 / 50 : ℝ) * Y := by
  have hUExp : (1 : ℝ) / 50 < (1 : ℝ) / 25 := by norm_num
  have hΦ : ∀ X : ℝ, 3 ≤ X →
      RightEdgeSmoothing (X ^ (1 / 25 : ℝ)) (gzPhiU (X ^ (1 / 25 : ℝ))) :=
    fun X hX => gzPhiU_right_edge_smoothing X hX
  have hbound_all : ∀ j : Fin 6, ∃ C > 0, ∀ (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
        ∑ d0 ∈ classSupport j X,
          ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            edgeWeight (gzPhiU (X ^ (1 / 25 : ℝ))) Y n * classCharVal j d0 n‖ ^ 2
        ≤ C * X ^ ((1 : ℝ) - 1 / 50) * Y := by
    intro j
    fin_cases j
    · exact edge_square_right_edge (concreteClassV2Decomp (0 : Fin 6) (by decide)) hb95 hUExp
        (fun X => gzPhiU (X ^ (1 / 25 : ℝ))) hΦ
    · exact edge_square_right_edge (concreteClassV2Decomp (1 : Fin 6) (by decide)) hb95 hUExp
        (fun X => gzPhiU (X ^ (1 / 25 : ℝ))) hΦ
    · exact edge_square_right_edge_odd (eps := oddPlieps (2 : Fin 6))
        (fun X hX => classSupport_subset_odd_sf (2 : Fin 6) (by linarith : (0 : ℝ) ≤ X))
        (fun n => oddPlieps_norm_le (2 : Fin 6) n)
        (fun X _hX _d0 hd0 n => classCharVal_odd_fold_F34 (Or.inl (by decide)) hd0 n)
        hb95 hUExp (fun X => gzPhiU (X ^ (1 / 25 : ℝ))) hΦ
    · exact edge_square_right_edge_odd (eps := oddPlieps (3 : Fin 6))
        (fun X hX => classSupport_subset_odd_sf (3 : Fin 6) (by linarith : (0 : ℝ) ≤ X))
        (fun n => oddPlieps_norm_le (3 : Fin 6) n)
        (fun X _hX _d0 hd0 n => classCharVal_odd_fold_F34 (Or.inr (by decide)) hd0 n)
        hb95 hUExp (fun X => gzPhiU (X ^ (1 / 25 : ℝ))) hΦ
    · exact edge_square_right_edge_odd (eps := oddPlieps (4 : Fin 6))
        (fun X hX => classSupport_subset_odd_sf (4 : Fin 6) (by linarith : (0 : ℝ) ≤ X))
        (fun n => oddPlieps_norm_le (4 : Fin 6) n)
        (fun X _hX _d0 hd0 n => classCharVal_odd_fold_F5 (by decide) hd0 n)
        hb95 hUExp (fun X => gzPhiU (X ^ (1 / 25 : ℝ))) hΦ
    · exact edge_square_right_edge_odd (eps := oddPlieps (5 : Fin 6))
        (fun X hX => classSupport_subset_odd_sf (5 : Fin 6) (by linarith : (0 : ℝ) ≤ X))
        (fun n => oddPlieps_norm_le (5 : Fin 6) n)
        (fun X _hX _d0 hd0 n => classCharVal_odd_fold_F6 (by decide) hd0 n)
        hb95 hUExp (fun X => gzPhiU (X ^ (1 / 25 : ℝ))) hΦ
  obtain ⟨C, hC, hbound⟩ := hbound_all j
  refine ⟨C, hC, fun X Y hX hY hYU hYX => ?_⟩
  calc ∑ d0 ∈ classSupport j X, ‖classEVal j d0 (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ^ 2
      = ∑ d0 ∈ classSupport j X,
          ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            edgeWeight (gzPhiU (X ^ (1 / 25 : ℝ))) Y n * classCharVal j d0 n‖ ^ 2 :=
        Finset.sum_congr rfl fun d0 _ => by rw [classEVal_eq_edgeWeight]
    _ ≤ C * X ^ ((1 : ℝ) - 1 / 50) * Y := hbound X Y hX hY hYU hYX
    _ = C * X ^ (49 / 50 : ℝ) * Y := by
        rw [show (1 : ℝ) - 1 / 50 = (49 / 50 : ℝ) by norm_num]

/-- **Reduction du champ `edge_square` a `HB95SieveHyp`** (atome litterature
Heath-Brown 1995 cor. 2) : pour `j ∈ {0,1}` via `concreteClassV2Decomp`
(instanciation `ClassV2JacobiDecomp` des caracteres `jacobiDirichletChar`) +
`edge_square_right_edge`, pour `j ≥ 2` via le pli impair direct
(`χ = 0` aux arguments pairs, `χ = ψ·J` aux impairs). Le champ `edge_square`
de `GZMergeAtoms` n'est donc plus un axiome libre : il ne depend que de
`hb95` (litterature). -/
theorem edge_square_field_of_hb95
    [DecidablePred (Squarefree : ℕ → Prop)] [DecidablePred (IsSquare : ℕ → Prop)]
    (hb95 : HB95SieveHyp) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : Fin 6) (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
        ∑ d₀ ∈ classSupport j X,
          ‖classEVal j d₀ (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ^ 2
        ≤ C1 * X ^ (49 / 50 : ℝ) * Y := by
  have hall : ∀ j : Fin 6, ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
        ∑ d0 ∈ classSupport j X,
          ‖classEVal j d0 (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ^ 2
        ≤ C * X ^ (49 / 50 : ℝ) * Y :=
    fun j => edge_square_class_bound j hb95
  choose C hQ using hall
  have hC : ∀ j : Fin 6, 0 < C j := fun j => (hQ j).1
  have hbound : ∀ (j : Fin 6) (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
        ∑ d0 ∈ classSupport j X,
          ‖classEVal j d0 (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ^ 2
        ≤ C j * X ^ (49 / 50 : ℝ) * Y := fun j => (hQ j).2
  refine ⟨∑ j : Fin 6, C j, ?_, fun j X Y hX hY hYU hYX => ?_⟩
  · exact Finset.sum_pos (fun i _ => hC i) ⟨0, Finset.mem_univ 0⟩
  · refine (hbound j X Y hX hY hYU hYX).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j))
        (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ X) _))
      (by linarith : (0 : ℝ) ≤ Y)

/-- Forme maitre `GZMasterAtoms.hb95_cor2` : filtre `Squarefree` + somme
    complete `[1, N]` (non filtree par parite). `HB95SieveHyp` s'en deduit par
    le pliage `a n = if Odd n then b n else 0`. -/
theorem hb95SieveHyp_of_master
    [DecidablePred (Squarefree : ℕ → Prop)] [DecidablePred (IsSquare : ℕ → Prop)]
    (hb_master : ∀ (ε : ℝ), ε > 0 → ∃ C > 0, ∀ (M N : ℕ) (a : ℕ → ℂ),
      (∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2)
      ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
        ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
          if IsSquare (n1 * n2) then ‖a n1‖ * ‖a n2‖ else 0) :
    HB95SieveHyp := by
  intro ε hε
  obtain ⟨C, hC, hmaster⟩ := hb_master ε hε
  refine ⟨C, hC, fun M N b => ?_⟩
  set a : ℕ → ℂ := fun n => if Odd n then b n else 0 with ha
  have hsum : ∀ d, (∑ n ∈ (Finset.Icc 1 N).filter Odd, b n * (jacobiSym (n : ℤ) d : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, a n * (jacobiSym (n : ℤ) d : ℂ) := by
    intro d
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Odd n <;> simp [ha, hn]
  have hsub : (Finset.Icc 1 M).filter (fun d => Odd d ∧ Squarefree d) ⊆
      (Finset.Icc 1 M).filter Squarefree := by
    intro d hd
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.2⟩
  have hpaireq :
      (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        if IsSquare (n1 * n2) then ‖a n1‖ * ‖a n2‖ else 0) =
      ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
        if IsSquare (n1 * n2) then ‖b n1‖ * ‖b n2‖ else 0 := by
    have hsubn : (Finset.Icc 1 N).filter Odd ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
    calc (∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
          if IsSquare (n1 * n2) then ‖a n1‖ * ‖a n2‖ else 0)
        = ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
            if IsSquare (n1 * n2) then
              (if Odd n1 ∧ Odd n2 then ‖b n1‖ * ‖b n2‖ else 0) else 0 := by
            refine Finset.sum_congr rfl fun n1 _ => Finset.sum_congr rfl fun n2 _ => ?_
            by_cases h1 : Odd n1 <;> by_cases h2 : Odd n2 <;> simp [ha, h1, h2]
      _ = ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
            if IsSquare (n1 * n2) then
              (if Odd n1 ∧ Odd n2 then ‖b n1‖ * ‖b n2‖ else 0) else 0 := by
            refine (Finset.sum_subset hsubn fun n1 hn1i hn1 => ?_).symm.trans
              (Finset.sum_congr rfl fun n1 _ =>
                (Finset.sum_subset hsubn fun n2 hn2i hn2 => ?_).symm)
            · refine Finset.sum_eq_zero fun n2 _ => ?_
              have ho : ¬ Odd n1 := fun h => hn1 (Finset.mem_filter.mpr ⟨hn1i, h⟩)
              simp [ho]
            · have ho : ¬ Odd n2 := fun h => hn2 (Finset.mem_filter.mpr ⟨hn2i, h⟩)
              simp [ho]
      _ = ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
            if IsSquare (n1 * n2) then ‖b n1‖ * ‖b n2‖ else 0 := by
            refine Finset.sum_congr rfl fun n1 hn1 => Finset.sum_congr rfl fun n2 hn2 => ?_
            have h1 : Odd n1 := (Finset.mem_filter.mp hn1).2
            have h2 : Odd n2 := (Finset.mem_filter.mp hn2).2
            simp [h1, h2]
  calc (∑ d ∈ (Finset.Icc 1 M).filter (fun d => Odd d ∧ Squarefree d),
          ‖∑ n ∈ (Finset.Icc 1 N).filter Odd, b n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2)
      = ∑ d ∈ (Finset.Icc 1 M).filter (fun d => Odd d ∧ Squarefree d),
          ‖∑ n ∈ Finset.Icc 1 N, a n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2 :=
        Finset.sum_congr rfl fun d _ => by rw [hsum d]
    _ ≤ ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
          ‖∑ n ∈ Finset.Icc 1 N, a n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ C * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
          ∑ n1 ∈ (Finset.Icc 1 N).filter Odd, ∑ n2 ∈ (Finset.Icc 1 N).filter Odd,
            if IsSquare (n1 * n2) then ‖b n1‖ * ‖b n2‖ else 0 := by
        have := hmaster M N a
        rwa [hpaireq] at this

/-- Variante du champ `edge_square` alimentee directement par l'atome
    `GZMasterAtoms.hb95_cor2` (forme maitre Squarefree + somme complete). -/
theorem edge_square_field_of_master
    [DecidablePred (Squarefree : ℕ → Prop)] [DecidablePred (IsSquare : ℕ → Prop)]
    (hb_master : ∀ (ε : ℝ), ε > 0 → ∃ C > 0, ∀ (M N : ℕ) (a : ℕ → ℂ),
      (∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2)
      ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
        ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
          if IsSquare (n1 * n2) then ‖a n1‖ * ‖a n2‖ else 0) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : Fin 6) (X Y : ℝ),
      3 ≤ X → 10 ≤ Y → X ^ (1 / 25 : ℝ) ≤ Y → Y ≤ X →
        ∑ d₀ ∈ classSupport j X,
          ‖classEVal j d₀ (gzPhiU (X ^ (1 / 25 : ℝ))) Y‖ ^ 2
        ≤ C1 * X ^ (49 / 50 : ℝ) * Y :=
  edge_square_field_of_hb95 (hb95SieveHyp_of_master hb_master)

/- ### I.7 Resume des hypotheses litterature residuelles (etat final)

Apres cette section, les SEULES hypotheses non prouvees du fichier
(`GZMergeAtoms` + `DirichletLNonvanishingRightOfHalf`) sont :

1. `hb95` — crible de Heath-Brown 1995 (corollaire 2, forme maitre
   `GZMasterAtoms.hb95_cor2` ; la forme "Odd + Squarefree" `HB95SieveHyp`
   utilisee ici s'en deduit par `hb95SieveHyp_of_master`). Alimente
   `edge_square` desormais REDUIT (plus un axiome libre :
   `edge_square_field_of_hb95` / `edge_square_field_of_master`).
2. `munsch` (via `lindelof`) — borne de Munsch/Lindelof sur `|L(1/2+it, χ)|`
   (champs `Shifted*` via `lindelof_grh`/`munsch_prop_2_3`).
3. `harper` — moments decales d'ordre 2 de Gao-Zhao Thm 1.1 a `σ = 1/2`
   (champs `shifted_core1`, `shifted_unit3`, `shifted_tail3`).
4. `perron_unsmoothed` — vrai Perron tronque pointwise (MV 5.2 + GZ 4.2)
   sur `X^{1/25} ≤ Y ≤ X` ; le moment `(4m-2)` est derive
   (`perron_unsmoothed_moment`).
5. `perron_smoothed` — formule de Perron lissee tronquee `t = X` SOUS GRH
   (jointure `charSum ↔ ∫|L|/(1+t)` ; hypothese
   `DirichletLNonvanishingRightOfHalf` requise : sans Lindelof, la coupure
   Mellin n'a pas de reste uniforme `O(1)`). La queue Mellin de `gzPhiU`
   (affine par morceaux, `O(U/|t|²)`) est absorbee uniformement par la
   troncature `Icc 0 X` (GZ §4 coupe a `E = max(Y, X^δ)`).
6. `littlewood` — borne zeta `χ = 1` (gap `littlewood_zeta_one_rh` ;
   structurellement jamais atteint ici puisque `d₀ = 1` est exclu des
   supports classes j = 0, 1 et les conducteurs `4d₀`, `8d₀` ≥ 4 pour
   j ≥ 2 — cf. audit q27).
7. `DirichletLNonvanishingRightOfHalf` — GRH Dirichlet `Re s > 1/2`
   (Alpoge 2026 : prouvee dans le projet grh-lean ; reste l'hypothese
   explicite des champs `shifted_*`/`perron_unsmoothed`).
-/

#print axioms smoothed_moment_field
#print axioms edge_moment_field
#print axioms minimalJutilaBackbone_of_atoms
#print axioms edge_square_field_of_hb95

/-! ## SECTION J : tronc capstone + dependances JutilaPV inlines

   Dependances `JutilaPV.*` recopiees dans des namespaces emboites
   (`KroneckerBridge`, `PolyVinogradov`, `ImprimitiveLiftCore`,
   `JutilaImprimitiveClosure`, `JutilaClosureComplete`,
   `JutilaSmallRealMoments`) pour que les references qualifiees des
   sources resolvent telles quelles. Les defs deja canoniques de GZMerge
   (`jacobiUnitsHom`, `jacobiDirichletChar`, `jacobiDirichletChar_apply_int`,
   `chiNegFourUnitsHom`, `chiNegFour`, `chiEightUnitsHom`, `chiEight`,
   `chiNegEightUnitsHom`, `chiNegEight`, `classCharF34`, `classCharF5`,
   `classCharF6`) ne sont PAS recopiees : les decls emboitees y renvoient
   par resolution de nom (namespace parent `JutilaPV.GZMerge`).
   Renames/suppressions appliques dans le tronc : lemme
   `card_filter_Icc_le_top` supprime (= `edge_card_filter_Icc_le` l.748) ;
   `classSupport_card_le` supprime, appels reccrits vers
   `classSupport_card_le_edge` (l.755, meme enonce). -/

/-- GRH de Dirichlet reelle (Alpoge 2026, projet grh-lean, `Main`) ;
    la `Prop` locale `DirichletLNonvanishingRightOfHalf` est defeq a celle
    de `Statements.lean`. -/
theorem grh_dirichlet : DirichletLNonvanishingRightOfHalf :=
  _root_.LFunction_ne_zero_of_half_lt_re

/-! ### J.1 : `KroneckerBridge` (classification des quadratiques primitifs) -/
namespace KroneckerBridge
theorem hensel_sq_two_pow {x : ℤ} (hx : (8 : ℤ) ∣ x - 1) :
    ∀ a : ℕ, 3 ≤ a → ∃ y : ℤ, Odd y ∧ ((2 : ℤ) ^ a) ∣ x - y ^ 2 := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact ⟨1, odd_one, by simpa using hx⟩
  | succ a ha ih =>
    rcases ih with ⟨y, ⟨m, rfl⟩, k, hk⟩
    refine ⟨(2 * m + 1) + (2 : ℤ) ^ (a - 1) * k, ?_, ?_⟩
    · refine Odd.add_even ⟨m, rfl⟩ ?_
      obtain ⟨b, hb⟩ : ∃ b, a - 1 = b + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hb, pow_succ']
      exact ⟨(2 : ℤ) ^ b * k, by ring⟩
    · have hpow1 : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ']
      have hpow2 : ∃ r : ℤ, ((2 : ℤ) ^ (a - 1)) ^ 2 = (2 : ℤ) ^ (a + 1) * r := by
        rw [← pow_mul]
        exact pow_dvd_pow 2 (by omega : a + 1 ≤ (a - 1) * 2)
      rcases hpow2 with ⟨r, hr⟩
      refine ⟨-k * m - r * k ^ 2, ?_⟩
      calc x - (2 * m + 1 + (2 : ℤ) ^ (a - 1) * k) ^ 2
          = (x - (2 * m + 1) ^ 2) - (2 * m + 1) * (2 * (2 : ℤ) ^ (a - 1)) * k
              - ((2 : ℤ) ^ (a - 1)) ^ 2 * k ^ 2 := by ring
        _ = (2 : ℤ) ^ a * k - (2 * m + 1) * (2 : ℤ) ^ a * k
              - (2 : ℤ) ^ (a + 1) * r * k ^ 2 := by rw [hk, ← hpow1, hr]
        _ = (2 : ℤ) ^ (a + 1) * (-k * m - r * k ^ 2) := by rw [pow_succ]; ring

/-- Pour tout `p` impair et `x ≡ 1 (mod p)`, `x` est un carré modulo `p^e` pour tout `e ≥ 1`. -/
theorem hensel_sq_odd_pow {p x : ℤ} (hp : Odd p) (hx : p ∣ x - 1) :
    ∀ e : ℕ, 1 ≤ e → ∃ y : ℤ, p ∣ y - 1 ∧ (p ^ e) ∣ x - y ^ 2 := by
  rcases hp with ⟨h, rfl⟩
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact ⟨1, by simp, by simpa using hx⟩
  | succ e he ih =>
    rcases ih with ⟨y, ⟨m, hm⟩, k, hk⟩
    have hy : y = 1 + (2 * h + 1) * m := by linarith
    let u : ℤ := h + 1
    refine ⟨y + (2 * h + 1) ^ e * u * k, ?_, ?_⟩
    · obtain ⟨b, rfl⟩ : ∃ b, e = b + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      refine ⟨m + (2 * h + 1) ^ b * u * k, ?_⟩
      rw [hy, pow_succ']; ring
    · obtain ⟨b, hb⟩ : ∃ b, e = b + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hpow : ((2 * h + 1 : ℤ) ^ e) ^ 2 =
          (2 * h + 1 : ℤ) ^ (e + 1) * (2 * h + 1 : ℤ) ^ b := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      refine ⟨-k * (1 + m + (2 * h + 1) * m) - (2 * h + 1) ^ b * u ^ 2 * k ^ 2, ?_⟩
      calc x - (y + (2 * h + 1) ^ e * u * k) ^ 2
          = (x - y ^ 2) - 2 * u * y * (2 * h + 1) ^ e * k
              - ((2 * h + 1) ^ e) ^ 2 * u ^ 2 * k ^ 2 := by ring
        _ = (2 * h + 1) ^ e * k - 2 * (h + 1) * (1 + (2 * h + 1) * m) * (2 * h + 1) ^ e * k
              - (2 * h + 1) ^ (e + 1) * (2 * h + 1) ^ b * u ^ 2 * k ^ 2 := by
            rw [hk, hy, hpow]
        _ = (2 * h + 1) ^ (e + 1) *
              (-k * (1 + m + (2 * h + 1) * m) - (2 * h + 1) ^ b * u ^ 2 * k ^ 2) := by
            rw [pow_succ]; ring

/-- Tout caractère quadratique `χ : DirichletCharacter ℂ (2^a)` (`a ≥ 3`) vaut `1`
    sur les entiers `x ≡ 1 (mod 8)` (donc se factorise modulo `8`). -/
theorem quadratic_char_trivial_on_one_mod_eight {a : ℕ} (ha : 3 ≤ a)
    (χ : DirichletCharacter ℂ (2 ^ a)) (hsq : χ ^ 2 = 1)
    {x : ℤ} (hx : (8 : ℤ) ∣ x - 1) :
    χ (x : ZMod (2 ^ a)) = 1 := by
  obtain ⟨y, hy_odd, k, hk⟩ := hensel_sq_two_pow hx a ha
  have hxeq : (x : ZMod (2 ^ a)) = (y : ZMod (2 ^ a)) ^ 2 := by
    have hsub : (Int.cast (x - y ^ 2) : ZMod (2 ^ a)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨k, by exact_mod_cast hk⟩
    rwa [Int.cast_sub, Int.cast_pow, sub_eq_zero] at hsub
  have hy_cop : IsCoprime y ((2 : ℤ) ^ a) := by
    refine IsCoprime.pow_right ?_
    rcases hy_odd with ⟨m, rfl⟩
    exact ⟨1, -m, by ring⟩
  have hy_unit : IsUnit (y : ZMod (2 ^ a)) := by
    rcases hy_cop with ⟨u, v, huv⟩
    have hz : (Int.cast (v * (2 : ℤ) ^ a) : ZMod (2 ^ a)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨v, by push_cast; ring⟩
    have hcast : (Int.cast (u * y + v * (2 : ℤ) ^ a) : ZMod (2 ^ a)) = Int.cast 1 :=
      congrArg Int.cast huv
    rw [Int.cast_add, hz, add_zero, Int.cast_mul, Int.cast_one] at hcast
    exact isUnit_iff_exists_inv'.2 ⟨(u : ZMod (2 ^ a)), hcast⟩
  rw [hxeq, map_pow]
  have h1 : (χ ^ 2) (y : ZMod (2 ^ a)) = 1 := by
    rw [hsq, ← hy_unit.unit_spec]
    exact MulChar.one_apply_coe _
  rw [pow_two, MulChar.mul_apply] at h1
  rwa [pow_two]
/-- Existence d'un non-résidu quadratique modulo tout premier impair `p`. -/
lemma exists_jacobiSym_eq_neg_one {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ∃ a : ℤ, jacobiSym a p = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n p])
  refine ⟨(u.val : ℤ), ?_⟩
  have hns : ¬ IsSquare ((u.val : ℤ) : ZMod p) := by
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hns

/-- **Théorème clé (Pont de Kronecker impair)** :
    pour tout `d₀ > 1` impair sans carré, `jacobiDirichletChar d₀` est **primitif**
    (ne se factorise par aucun diviseur strict `f ∣ d₀`, `f < d₀`). -/
theorem jacobiDirichletChar_isPrimitive {d₀ : ℕ} [NeZero d₀]
    (hd1 : 1 < d₀) (hodd : Odd d₀) (hsf : Squarefree d₀) :
    (jacobiDirichletChar d₀).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  set f := (jacobiDirichletChar d₀).conductor
  have hf_dvd : f ∣ d₀ := DirichletCharacter.conductor_dvd_level _
  rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hf_dvd) with hf_lt | hf_eq
  swap
  · exact hf_eq
  -- Il existe un premier `p ∣ d₀` tel que `¬ p ∣ f` (car `d₀` est sans carré)
  obtain ⟨m, hm_eq⟩ := hf_dvd
  have hm_gt1 : 1 < m := by nlinarith
  obtain ⟨p, hp_prime, hp_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hp_dvd_d0 : p ∣ d₀ := dvd_trans hp_dvd_m ⟨f, by linarith [mul_comm f m]⟩
  obtain ⟨q, hd0_eq⟩ := hp_dvd_d0
  have hcop_pq : Nat.Coprime p q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hr_p : r ∣ p := dvd_trans hr_dvd (Nat.gcd_dvd_left p q)
    have hr_q : r ∣ q := dvd_trans hr_dvd (Nat.gcd_dvd_right p q)
    have hmul : r * r ∣ d₀ := by
      rw [hd0_eq]; exact mul_dvd_mul hr_p hr_q
    exact hr_prime.not_isUnit (hsf r hmul)
  have hp_ndvd_f : ¬ p ∣ f := by
    intro hpf
    have hpp : p * p ∣ d₀ := by
      rw [hm_eq]; exact mul_dvd_mul hpf hp_dvd_m
    exact hp_prime.not_isUnit (hsf p hpp)
  have hf_dvd_q : f ∣ q := by
    have hcop_fp : Nat.Coprime f p :=
      (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_f).symm
    exact hcop_fp.dvd_of_dvd_mul_left (by rw [← hd0_eq]; exact ⟨m, hm_eq⟩)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega
  -- Choix d'un non-résidu `a` mod `p` et relèvement CRT `x' ≡ a (mod p)`, `x' ≡ 1 (mod q)`
  obtain ⟨a, ha⟩ := exists_jacobiSym_eq_neg_one hp_prime hp_ne2
  haveI : NeZero p := ⟨hp_prime.ne_zero⟩
  obtain ⟨x', hxp', hxq'⟩ := Nat.chineseRemainder hcop_pq ((a : ZMod p).val) 1
  have hx_mod_p : ((x' : ℤ) : ZMod p) = (a : ZMod p) := by
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff x' _ p).mpr hxp',
        ZMod.natCast_zmod_val]
  have hx_mod_q : ((x' : ℤ) : ZMod q) = 1 := by
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff x' 1 q).mpr hxq', Nat.cast_one]
  -- Alors `J(x' | d₀) = J(x' | p) * J(x' | q) = (-1) * 1 = -1`
  have hq_ne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hd0_eq
    omega
  have hj_x : jacobiSym (x' : ℤ) d₀ = -1 := by
    rw [hd0_eq, jacobiSym.mul_right' (x' : ℤ) hp_prime.pos.ne' hq_ne]
    have hjp : jacobiSym (x' : ℤ) p = -1 := by
      rw [ZMod.intCast_eq_intCast_iff] at hx_mod_p
      exact (jacobiSym.mod_left' hx_mod_p).trans ha
    have hjq : jacobiSym (x' : ℤ) q = 1 := by
      have hq1 : (x' : ℤ) ≡ 1 [ZMOD (q : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hx_mod_q)
      exact (jacobiSym.mod_left' hq1).trans (jacobiSym.one_left q)
    rw [hjp, hjq]; ring
  -- Pourtant `x' ≡ 1 (mod f)` et `gcd(x', d₀) = 1`, donc `χ(x') = χ(1) = 1` !
  have hx_mod_f : ((x' : ℤ) : ZMod f) = 1 := by
    have hq1 : (q : ℤ) ∣ (x' : ℤ) - 1 := by
      have h0 : (Int.cast ((x' : ℤ) - 1) : ZMod q) = 0 := by
        rw [Int.cast_sub, Int.cast_one, hx_mod_q, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hf1 : (f : ℤ) ∣ (x' : ℤ) - 1 := dvd_trans (Int.ofNat_dvd.mpr hf_dvd_q) hq1
    have h0f : (Int.cast ((x' : ℤ) - 1) : ZMod f) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf1
    rwa [Int.cast_sub, Int.cast_one, sub_eq_zero] at h0f
  have hx_unit : IsUnit ((x' : ℤ) : ZMod d₀) := by
    have hnc : jacobiSym (x' : ℤ) d₀ ≠ 0 := by rw [hj_x]; norm_num
    have hcop : Nat.Coprime (x' : ℤ).natAbs d₀ := by
      by_contra hncop
      have hgg : Int.gcd (x' : ℤ) (d₀ : ℤ) = Nat.gcd (x' : ℤ).natAbs d₀ := by
        rw [Int.gcd_natCast_natCast, Int.natAbs_natCast]
      exact hnc (jacobiSym.eq_zero_iff_not_coprime.mpr (by rwa [hgg]))
    have hu := (ZMod.isUnit_iff_coprime (x' : ℤ).natAbs d₀).mpr hcop
    have hxz : (((x' : ℤ).natAbs : ℕ) : ZMod d₀) = ((x' : ℤ) : ZMod d₀) := by
      rw [Int.natAbs_natCast x', Int.cast_natCast]
    rwa [hxz] at hu
  have hfact := DirichletCharacter.factorsThrough_conductor (jacobiDirichletChar d₀)
  have hval1 : jacobiDirichletChar d₀ ((x' : ℤ) : ZMod d₀) = 1 := by
    rcases hfact with ⟨hfd, χf, hχf⟩
    rw [hχf,
        show ((x' : ℤ) : ZMod d₀) = ((hx_unit.unit : (ZMod d₀)ˣ) : ZMod d₀) from
          hx_unit.unit_spec.symm,
        DirichletCharacter.changeLevel_eq_cast_of_dvd _ hfd, hx_unit.unit_spec,
        ZMod.cast_intCast hfd, hx_mod_f, map_one]
  rw [jacobiDirichletChar_apply_int, hj_x] at hval1
  norm_num at hval1

theorem chiNegFour_apply_three : chiNegFour (3 : ZMod 4) = -1 := by
  show MulChar.ofUnitHom chiNegFourUnitsHom
      ((⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) : ZMod 4) = -1
  rw [MulChar.ofUnitHom_coe]
  have hn : ((⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) : ZMod 4) ≠ 1 := by decide
  have he : chiNegFourUnitsHom (⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) = (-1 : ℂˣ) := by
    simp only [chiNegFourUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hn]
  rw [he]
  simp

theorem chiEight_apply_five : chiEight (5 : ZMod 8) = -1 := by
  show MulChar.ofUnitHom chiEightUnitsHom
      ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = -1
  rw [MulChar.ofUnitHom_coe]
  have hn : ¬ (((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = 1 ∨
      ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = 7) := by decide
  have he : chiEightUnitsHom (⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) = (-1 : ℂˣ) := by
    simp only [chiEightUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hn]
  rw [he]
  simp

theorem chiNegEight_apply_five : chiNegEight (5 : ZMod 8) = -1 := by
  show MulChar.ofUnitHom chiNegEightUnitsHom
      ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = -1
  rw [MulChar.ofUnitHom_coe]
  have hn : ¬ (((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = 1 ∨
      ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = 3) := by decide
  have he : chiNegEightUnitsHom (⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) = (-1 : ℂˣ) := by
    simp only [chiNegEightUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hn]
  rw [he]
  simp

/-- `χ_{-4}` est primitif de conducteur `4` (`3 ≡ 1 mod 2`, mais `χ_{-4}(3) = -1 ≠ 1`). -/
theorem chiNegFour_isPrimitive : chiNegFour.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiNegFour.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level _
  have hpos : 0 < chiNegFour.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
  by_contra hne
  have hle2 : chiNegFour.conductor ∣ 2 := by
    have hlt : chiNegFour.conductor < 4 :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    interval_cases chiNegFour.conductor <;> omega
  have hfact := DirichletCharacter.factorsThrough_conductor chiNegFour
  rcases hfact with ⟨hd', χf, hχf⟩
  haveI : NeZero (4 : ℕ) := ⟨by decide⟩
  have h3_eq_1 : (3 : ZMod chiNegFour.conductor) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hle2 with h | h <;> rw [h] <;> decide
  have hval : chiNegFour (3 : ZMod 4) = 1 := by
    rw [hχf,
        show (3 : ZMod 4) = ((⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) : ZMod 4) from rfl,
        DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd', ZMod.cast_eq_val]
    have hv : (3 : ZMod 4).val = 3 := by decide
    rw [hv, Nat.cast_ofNat, h3_eq_1, map_one]
  rw [chiNegFour_apply_three] at hval
  norm_num at hval

/-- `χ_8` est primitif de conducteur `8` (`5 ≡ 1 mod 4`, mais `χ_8(5) = -1 ≠ 1`). -/
theorem chiEight_isPrimitive : chiEight.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiEight.conductor ∣ 8 := DirichletCharacter.conductor_dvd_level _
  have hpos : 0 < chiEight.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
  by_contra hne
  have hle4 : chiEight.conductor ∣ 4 := by
    have hlt : chiEight.conductor < 8 :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    interval_cases chiEight.conductor <;> omega
  rcases DirichletCharacter.factorsThrough_conductor chiEight with ⟨hd', χf, hχf⟩
  haveI : NeZero (8 : ℕ) := ⟨by decide⟩
  have h5_eq_1 : (5 : ZMod chiEight.conductor) = 1 := by
    have hb : chiEight.conductor ≤ 4 := Nat.le_of_dvd (by omega) hle4
    interval_cases chiEight.conductor <;>
      first | decide | (exact absurd hle4 (by decide))
  have hval : chiEight (5 : ZMod 8) = 1 := by
    rw [hχf,
        show (5 : ZMod 8) = ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) from rfl,
        DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd', ZMod.cast_eq_val]
    have hv : (5 : ZMod 8).val = 5 := by decide
    rw [hv, Nat.cast_ofNat, h5_eq_1, map_one]
  rw [chiEight_apply_five] at hval
  norm_num at hval

/-- `χ_{-8}` est primitif de conducteur `8` (`5 ≡ 1 mod 4`, mais `χ_{-8}(5) = -1 ≠ 1`). -/
theorem chiNegEight_isPrimitive : chiNegEight.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiNegEight.conductor ∣ 8 := DirichletCharacter.conductor_dvd_level _
  have hpos : 0 < chiNegEight.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
  by_contra hne
  have hle4 : chiNegEight.conductor ∣ 4 := by
    have hlt : chiNegEight.conductor < 8 :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    interval_cases chiNegEight.conductor <;> omega
  rcases DirichletCharacter.factorsThrough_conductor chiNegEight with ⟨hd', χf, hχf⟩
  haveI : NeZero (8 : ℕ) := ⟨by decide⟩
  have h5_eq_1 : (5 : ZMod chiNegEight.conductor) = 1 := by
    have hb : chiNegEight.conductor ≤ 4 := Nat.le_of_dvd (by omega) hle4
    interval_cases chiNegEight.conductor <;>
      first | decide | (exact absurd hle4 (by decide))
  have hval : chiNegEight (5 : ZMod 8) = 1 := by
    rw [hχf,
        show (5 : ZMod 8) = ((⟨5, 5, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) from rfl,
        DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd', ZMod.cast_eq_val]
    have hv : (5 : ZMod 8).val = 5 := by decide
    rw [hv, Nat.cast_ofNat, h5_eq_1, map_one]
  rw [chiNegEight_apply_five] at hval
  norm_num at hval


/-! ### Partie D : Produit copremier de caractères primitifs et assemblage des 6 classes -/

/-- Lemme auxiliaire : si `χ : DirichletCharacter ℂ q` vaut `1` sur toute unité `u`
    vérifiant `castHom hdvd (ZMod d) u = 1`, alors `χ.conductor ∣ d`. -/
lemma conductor_dvd_of_trivial_on_ker {q d : ℕ} [NeZero q] [NeZero d] (hdvd : d ∣ q)
    (χ : DirichletCharacter ℂ q)
    (htriv : ∀ u : (ZMod q)ˣ, ZMod.castHom hdvd (ZMod d) (u : ZMod q) = 1 → χ (u : ZMod q) = 1) :
    χ.conductor ∣ d := by
  apply DirichletCharacter.conductor_dvd_of_mem_conductorSet
  rw [DirichletCharacter.mem_conductorSet_iff,
      DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd]
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  apply Units.ext
  rw [MulChar.coe_toUnitHom, Units.val_one]
  apply htriv u
  have hv := congr_arg Units.val hu
  rw [ZMod.unitsMap_val] at hv
  simpa [ZMod.castHom_apply] using hv

/-- **Produit copremier de caractères primitifs** (auto-contenu par CRT) :
    si `χ₁` mod `q₁` et `χ₂` mod `q₂` sont primitifs avec `Coprime q₁ q₂`,
    leur produit modulo `q₁ * q₂` est primitif de conducteur `q₁ * q₂`. -/
theorem mul_changeLevel_isPrimitive_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h1 : χ₁.IsPrimitive) (h2 : χ₂.IsPrimitive) :
    (χ₁.changeLevel (dvd_mul_right q₁ q₂) *
      χ₂.changeLevel (dvd_mul_left q₂ q₁)).IsPrimitive := by
  set χ := χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁) with hχ
  rw [DirichletCharacter.isPrimitive_def] at h1 h2 ⊢
  have hf_dvd : χ.conductor ∣ q₁ * q₂ := DirichletCharacter.conductor_dvd_level χ
  set f := χ.conductor
  set f₁ := Nat.gcd f q₁
  set f₂ := Nat.gcd f q₂
  haveI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd (Nat.pos_of_ne_zero (NeZero.ne _))
  haveI : NeZero f₁ := ⟨Nat.gcd_ne_zero_left (by omega)⟩
  haveI : NeZero f₂ := ⟨Nat.gcd_ne_zero_left (by omega)⟩
  -- Étape 1 : montrer `q₁ ∣ f₁` en testant `x ≡ u (mod q₁), x ≡ 1 (mod q₂)`
  have hq1_dvd_f1 : q₁ ∣ f₁ := by
    rw [← h1]
    apply conductor_dvd_of_trivial_on_ker (Nat.gcd_dvd_right f q₁) χ₁
    intro u hu
    let crt := ZMod.chineseRemainder hcop
    let x_ring : ZMod (q₁ * q₂) := crt.symm ((u : ZMod q₁), (1 : ZMod q₂))
    have hx_q1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x_ring = (u : ZMod q₁) := by
      have h1' : ((ZMod.cast x_ring : ZMod q₁ × ZMod q₂)).fst = (u : ZMod q₁) :=
        congr_arg Prod.fst (crt.apply_symm_apply ((u : ZMod q₁), (1 : ZMod q₂)))
      rw [Prod.fst_zmod_cast] at h1'
      exact h1'
    have hx_q2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x_ring = 1 := by
      have h1' : ((ZMod.cast x_ring : ZMod q₁ × ZMod q₂)).snd = (1 : ZMod q₂) :=
        congr_arg Prod.snd (crt.apply_symm_apply ((u : ZMod q₁), (1 : ZMod q₂)))
      rw [Prod.snd_zmod_cast] at h1'
      exact h1'
    have hx_unit : IsUnit x_ring := by
      have h12 : IsUnit ((u : ZMod q₁), (1 : ZMod q₂)) :=
        Prod.isUnit_iff.mpr ⟨u.isUnit, isUnit_one⟩
      have := h12.map crt.symm.toRingHom
      simpa [x_ring] using this
    -- `x_ring ≡ 1 (mod f₁)` et `x_ring ≡ 1 (mod f₂)` donc `x_ring ≡ 1 (mod f)`
    have hf_eq : f = f₁ * f₂ :=
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hf_dvd |>.symm
    have h1_z : (f₁ : ℤ) ∣ (x_ring.val : ℤ) - 1 := by
      have hcast : (ZMod.cast x_ring : ZMod f₁) = 1 := by
        have h := congr_arg (ZMod.castHom (Nat.gcd_dvd_right f q₁) (ZMod f₁)) hx_q1
        rw [hu, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply] at h
        exact h
      have hz : (Int.cast ((x_ring.val : ℤ) - 1) : ZMod f₁) = 0 := by
        rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, ← ZMod.cast_eq_val, hcast, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have h2_z : (f₂ : ℤ) ∣ (x_ring.val : ℤ) - 1 := by
      have hcast : (ZMod.cast x_ring : ZMod f₂) = 1 := by
        have h := congr_arg (ZMod.castHom (Nat.gcd_dvd_right f q₂) (ZMod f₂)) hx_q2
        rw [map_one, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply] at h
        exact h
      have hz : (Int.cast ((x_ring.val : ℤ) - 1) : ZMod f₂) = 0 := by
        rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, ← ZMod.cast_eq_val, hcast, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hcop_f : IsCoprime (f₁ : ℤ) (f₂ : ℤ) :=
      Nat.Coprime.isCoprime (hcop.coprime_dvd_left (Nat.gcd_dvd_right f q₁)
        |>.coprime_dvd_right (Nat.gcd_dvd_right f q₂))
    have hprod_z : (f : ℤ) ∣ (x_ring.val : ℤ) - 1 := by
      rw [hf_eq, Nat.cast_mul]; exact hcop_f.mul_dvd h1_z h2_z
    have hx_f : (ZMod.cast x_ring : ZMod f) = 1 := by
      have hz : (Int.cast ((x_ring.val : ℤ) - 1) : ZMod f) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hprod_z
      have hx1 : ((x_ring.val : ℕ) : ZMod f) = 1 := by
        rwa [Int.cast_sub, Int.cast_one, Int.cast_natCast, sub_eq_zero] at hz
      have hmn := map_natCast (ZMod.castHom hf_dvd (ZMod f)) x_ring.val
      rw [ZMod.natCast_zmod_val] at hmn
      show (ZMod.castHom hf_dvd (ZMod f)) x_ring = 1
      rw [hmn]
      exact hx1
    rcases DirichletCharacter.factorsThrough_conductor χ with ⟨hd'', χf, hχf⟩
    have hχ_one : χ x_ring = 1 := by
      rw [hχf,
          show x_ring = ((hx_unit.unit : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) from
            hx_unit.unit_spec.symm,
          DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd'', hx_unit.unit_spec]
      rw [hx_f, map_one]
    have hχ_eval : χ x_ring = χ₁ (u : ZMod q₁) := by
      rw [hχ, MulChar.mul_apply]
      rw [show x_ring = ((hx_unit.unit : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) from
            hx_unit.unit_spec.symm,
          DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_right q₁ q₂),
          DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_left q₂ q₁),
          hx_unit.unit_spec]
      show χ₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x_ring) *
            χ₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x_ring) = χ₁ (u : ZMod q₁)
      rw [hx_q1, hx_q2, map_one, mul_one]
    exact hχ_eval.symm.trans hχ_one
  -- Étape 2 : par symétrie `q₂ ∣ f₂`, d'où `q₁ * q₂ ∣ f`
  have hq2_dvd_f2 : q₂ ∣ f₂ := by
    rw [← h2]
    apply conductor_dvd_of_trivial_on_ker (Nat.gcd_dvd_right f q₂) χ₂
    intro u hu
    let crt := ZMod.chineseRemainder hcop
    let x_ring : ZMod (q₁ * q₂) := crt.symm ((1 : ZMod q₁), (u : ZMod q₂))
    have hx_q1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x_ring = 1 := by
      have h1' : ((ZMod.cast x_ring : ZMod q₁ × ZMod q₂)).fst = (1 : ZMod q₁) :=
        congr_arg Prod.fst (crt.apply_symm_apply ((1 : ZMod q₁), (u : ZMod q₂)))
      rw [Prod.fst_zmod_cast] at h1'
      exact h1'
    have hx_q2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x_ring = (u : ZMod q₂) := by
      have h1' : ((ZMod.cast x_ring : ZMod q₁ × ZMod q₂)).snd = (u : ZMod q₂) :=
        congr_arg Prod.snd (crt.apply_symm_apply ((1 : ZMod q₁), (u : ZMod q₂)))
      rw [Prod.snd_zmod_cast] at h1'
      exact h1'
    have hx_unit : IsUnit x_ring := by
      have h12 : IsUnit ((1 : ZMod q₁), (u : ZMod q₂)) :=
        Prod.isUnit_iff.mpr ⟨isUnit_one, u.isUnit⟩
      have := h12.map crt.symm.toRingHom
      simpa [x_ring] using this
    have h1_z : (f₁ : ℤ) ∣ (x_ring.val : ℤ) - 1 := by
      have hcast : (ZMod.cast x_ring : ZMod f₁) = 1 := by
        have h := congr_arg (ZMod.castHom (Nat.gcd_dvd_right f q₁) (ZMod f₁)) hx_q1
        rw [map_one, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply] at h
        exact h
      have hz : (Int.cast ((x_ring.val : ℤ) - 1) : ZMod f₁) = 0 := by
        rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, ← ZMod.cast_eq_val, hcast, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have h2_z : (f₂ : ℤ) ∣ (x_ring.val : ℤ) - 1 := by
      have hcast : (ZMod.cast x_ring : ZMod f₂) = 1 := by
        have h := congr_arg (ZMod.castHom (Nat.gcd_dvd_right f q₂) (ZMod f₂)) hx_q2
        rw [hu, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply] at h
        exact h
      have hz : (Int.cast ((x_ring.val : ℤ) - 1) : ZMod f₂) = 0 := by
        rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, ← ZMod.cast_eq_val, hcast, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hcop_f : IsCoprime (f₁ : ℤ) (f₂ : ℤ) :=
      Nat.Coprime.isCoprime (hcop.coprime_dvd_left (Nat.gcd_dvd_right f q₁)
        |>.coprime_dvd_right (Nat.gcd_dvd_right f q₂))
    have hf_dvd_f12 : f ∣ f₁ * f₂ := by
      have hf_eq : f = f₁ * f₂ :=
        (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hf_dvd |>.symm
      exact dvd_of_eq hf_eq
    have hprod_z : (f : ℤ) ∣ (x_ring.val : ℤ) - 1 :=
      dvd_trans (Int.ofNat_dvd.mpr hf_dvd_f12)
        (by rw [Nat.cast_mul]; exact hcop_f.mul_dvd h1_z h2_z)
    have hx_f : (ZMod.cast x_ring : ZMod f) = 1 := by
      have hz : (Int.cast ((x_ring.val : ℤ) - 1) : ZMod f) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hprod_z
      have hx1 : ((x_ring.val : ℕ) : ZMod f) = 1 := by
        rwa [Int.cast_sub, Int.cast_one, Int.cast_natCast, sub_eq_zero] at hz
      have hmn := map_natCast (ZMod.castHom hf_dvd (ZMod f)) x_ring.val
      rw [ZMod.natCast_zmod_val] at hmn
      show (ZMod.castHom hf_dvd (ZMod f)) x_ring = 1
      rw [hmn]
      exact hx1
    rcases DirichletCharacter.factorsThrough_conductor χ with ⟨hd'', χf, hχf⟩
    have hχ_one : χ x_ring = 1 := by
      rw [hχf,
          show x_ring = ((hx_unit.unit : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) from
            hx_unit.unit_spec.symm,
          DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd'', hx_unit.unit_spec]
      rw [hx_f, map_one]
    have hχ_eval : χ x_ring = χ₂ (u : ZMod q₂) := by
      rw [hχ, MulChar.mul_apply]
      rw [show x_ring = ((hx_unit.unit : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) from
            hx_unit.unit_spec.symm,
          DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_right q₁ q₂),
          DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_left q₂ q₁),
          hx_unit.unit_spec]
      show χ₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x_ring) *
            χ₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x_ring) = χ₂ (u : ZMod q₂)
      rw [hx_q1, hx_q2, map_one, one_mul]
    exact hχ_eval.symm.trans hχ_one
  exact Nat.dvd_antisymm hf_dvd
    (hcop.mul_dvd_of_dvd_of_dvd
      (dvd_trans hq1_dvd_f1 (Nat.gcd_dvd_left f q₁))
      (dvd_trans hq2_dvd_f2 (Nat.gcd_dvd_left f q₂)))
theorem classCharF5_isPrimitive {d₀ : ℕ} [NeZero d₀]
    (hd1 : 1 < d₀) (hodd : Odd d₀) (hsf : Squarefree d₀) :
    (classCharF5 d₀).IsPrimitive := by
  have hcop : Nat.Coprime 8 d₀ := by
    rcases hodd with ⟨k, rfl⟩
    exact (Nat.coprime_two_left.mpr (odd_two_mul_add_one k)).pow_left 3
  exact mul_changeLevel_isPrimitive_of_coprime hcop chiEight_isPrimitive
    (jacobiDirichletChar_isPrimitive hd1 hodd hsf)


/-- **Théorème réciproque impair** : si `χ : DirichletCharacter ℂ q` est primitif,
    quadratique (`χ ^ 2 = 1`) et `Odd q`, alors `Squarefree q`. -/
theorem squarefree_of_isPrimitive_quadratic_odd {q : ℕ} [NeZero q]
    (hodd : Odd q) (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    Squarefree q := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp_dvd
  -- Par l'absurde : si `p * p ∣ q`, écrivons `q = p^e * m` avec `e ≥ 2` et `Coprime p m`.
  set e := q.factorization p
  have he_ge2 : 2 ≤ e := by
    have hdvd_pow : p ^ 2 ∣ q := by simpa [sq] using hpp_dvd
    exact (hp.pow_dvd_iff_le_factorization (NeZero.ne q)).mp hdvd_pow
  have hpe_dvd : p ^ e ∣ q := Nat.ordProj_dvd q p
  set m := q / p ^ e
  have hq_eq : p ^ e * m = q := Nat.mul_div_cancel' hpe_dvd
  have hcop_pm : Nat.Coprime (p ^ e) m :=
    (Nat.coprime_ordCompl hp (NeZero.ne q)).pow_left e
  have hp_odd : Odd (p : ℤ) := by
    have hp_dvd_q : p ∣ q := dvd_trans (dvd_mul_left p p) hpp_dvd
    rcases hodd with ⟨k, hk⟩
    rcases hp_dvd_q with ⟨r, hr⟩
    by_contra hne_odd
    have hev : Even p := Nat.not_odd_iff_even.mp (by
      intro ho
      rcases ho with ⟨k', rfl⟩
      exact hne_odd ⟨(k' : ℤ), by push_cast; ring⟩)
    rcases hev with ⟨t, rfl⟩
    have hcq : q = t * r + t * r := by rw [hr]; ring
    omega
  -- Montrons que `χ` se factorise par `d := p * m < q`, contredisant `χ.IsPrimitive` !
  set d := p * m
  have hd_dvd_q : d ∣ q := by
    rw [← hq_eq]
    have hdiv := mul_dvd_mul_right (pow_dvd_pow p (by omega : 1 ≤ e)) m
    rwa [pow_one] at hdiv
  haveI : NeZero d := ⟨by
    intro hd0
    have hq0 : m = 0 := by cases mul_eq_zero.mp hd0 with
      | inl hp0 => exact absurd hp0 hp.ne_zero
      | inr hm0 => exact hm0
    rw [hq0, mul_zero] at hq_eq
    exact NeZero.ne q hq_eq.symm⟩
  have hcond_dvd_d : χ.conductor ∣ d := by
    apply conductor_dvd_of_trivial_on_ker hd_dvd_q χ
    intro u hu
    -- `u ≡ 1 (mod p * m)` implique `u.val ≡ 1 (mod p)` et `u.val ≡ 1 (mod m)`
    have hd_z : (d : ℤ) ∣ ((u : ZMod q).val : ℤ) - 1 := by
      have hc : (((u : ZMod q).val : ℤ) : ZMod d) = 1 := by
        have h1 : ZMod.castHom hd_dvd_q (ZMod d) (u : ZMod q) = 1 := hu
        rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
        exact_mod_cast h1
      have hz : (Int.cast ((u : ZMod q).val - 1) : ZMod d) = 0 := by
        rw [Int.cast_sub, Int.cast_one, hc, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hp_z : (p : ℤ) ∣ ((u : ZMod q).val : ℤ) - 1 :=
      dvd_trans ⟨(m : ℤ), by push_cast [d]; ring⟩ hd_z
    have hm_z : (m : ℤ) ∣ ((u : ZMod q).val : ℤ) - 1 :=
      dvd_trans ⟨(p : ℤ), by push_cast [d]; ring⟩ hd_z
    -- Par `hensel_sq_odd_pow`, `u.val` est un carré `y₁^2` modulo `p^e`, et `1^2` modulo `m` !
    obtain ⟨y₁, _, hy₁⟩ := hensel_sq_odd_pow hp_odd hp_z e (by omega)
    let crt := ZMod.chineseRemainder hcop_pm
    let y_mod : ZMod (p ^ e * m) := crt.symm ((y₁ : ZMod (p ^ e)), (1 : ZMod m))
    let y_q : ZMod q := ZMod.castHom (by rw [hq_eq]) (ZMod q) y_mod
    have hy_sq : (u : ZMod q) = y_q ^ 2 := by
      -- Vérification par CRT sur `p^e` et `m`
      have hq_dvd : q ∣ p ^ e * m := by rw [hq_eq]
      have hyq_eq : ZMod.castHom hq_dvd (ZMod q) y_mod = y_q := Eq.refl _
      have hpe_div : ((p ^ e : ℕ) : ℤ) ∣ ((u : ZMod q).val : ℤ) - (y_q.val : ℤ) ^ 2 := by
        have hy_pe : ((y_q.val : ℤ) : ZMod (p ^ e)) = (y₁ : ZMod (p ^ e)) := by
          rw [Int.cast_natCast, ← ZMod.cast_eq_val]
          show (ZMod.castHom (show p ^ e ∣ q from ⟨m, hq_eq.symm⟩) (ZMod (p ^ e))) y_q =
            (y₁ : ZMod (p ^ e))
          rw [← hyq_eq, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply]
          have h1 : ((ZMod.cast y_mod : ZMod (p ^ e) × ZMod m)).fst = (y₁ : ZMod (p ^ e)) :=
            congr_arg Prod.fst (crt.apply_symm_apply ((y₁ : ZMod (p ^ e)), (1 : ZMod m)))
          rw [Prod.fst_zmod_cast] at h1
          exact h1
        have hymod : ((y_q.val : ℤ)) ≡ y₁ [ZMOD (p ^ e)] :=
          (ZMod.intCast_eq_intCast_iff _ _ _).mp hy_pe
        have humod : ((u : ZMod q).val : ℤ) ≡ y₁ ^ 2 [ZMOD (p ^ e)] :=
          (Int.modEq_iff_dvd.mpr (by simpa using hy₁)).symm
        have hymod2 : (↑y_q.val : ℤ) ^ 2 ≡ y₁ ^ 2 [ZMOD (p ^ e)] := by
          rw [pow_two, pow_two]
          exact hymod.mul hymod
        exact Int.modEq_iff_dvd.mp (hymod2.trans humod.symm)
      have hm_div : (m : ℤ) ∣ ((u : ZMod q).val : ℤ) - (y_q.val : ℤ) ^ 2 := by
        have hy_m : ((y_q.val : ℤ) : ZMod m) = 1 := by
          rw [Int.cast_natCast, ← ZMod.cast_eq_val]
          show (ZMod.castHom
            (show m ∣ q from ⟨p ^ e, by rw [mul_comm]; exact hq_eq.symm⟩) (ZMod m)) y_q =
            (1 : ZMod m)
          rw [← hyq_eq, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply]
          have h1 : ((ZMod.cast y_mod : ZMod (p ^ e) × ZMod m)).snd = (1 : ZMod m) :=
            congr_arg Prod.snd (crt.apply_symm_apply ((y₁ : ZMod (p ^ e)), (1 : ZMod m)))
          rw [Prod.snd_zmod_cast] at h1
          exact h1
        have hymod : ((y_q.val : ℤ)) ≡ 1 [ZMOD m] := by
          rw [← Int.cast_one] at hy_m
          exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hy_m
        have humod : ((u : ZMod q).val : ℤ) ≡ 1 [ZMOD m] :=
          (Int.modEq_iff_dvd.mpr hm_z).symm
        have hymod2 : (↑y_q.val : ℤ) ^ 2 ≡ 1 [ZMOD m] := by
          rw [pow_two]
          simpa using hymod.mul hymod
        exact Int.modEq_iff_dvd.mp (hymod2.trans humod.symm)
      have hq_div : (q : ℤ) ∣ ((u : ZMod q).val : ℤ) - (y_q.val : ℤ) ^ 2 := by
        have ee : (q : ℤ) = ((p ^ e : ℕ) : ℤ) * m := by exact_mod_cast hq_eq.symm
        rw [ee]
        exact hcop_pm.isCoprime.mul_dvd hpe_div hm_div
      have heq : ((u : ZMod q).val : ZMod q) = ((y_q.val : ZMod q)) ^ 2 := by
        have hz : (Int.cast ((u : ZMod q).val - (y_q.val : ℤ) ^ 2) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_div
        push_cast at hz
        rw [sub_eq_zero] at hz
        exact hz
      simp only [ZMod.natCast_zmod_val] at heq
      exact heq
    have hy_unit : IsUnit y_q := by
      have hu2 : IsUnit (y_q ^ 2) := hy_sq ▸ u.isUnit
      rcases hu2 with ⟨w, hw⟩
      refine isUnit_iff_exists_inv.2 ⟨y_q * w.inv, ?_⟩
      rw [← mul_assoc, ← pow_two, ← hw]
      exact w.val_inv
    rw [hy_sq, map_pow]
    have h1 : (χ ^ 2) y_q = 1 := by
      rw [hsq, ← hy_unit.unit_spec]
      exact MulChar.one_apply_coe _
    rw [pow_two, MulChar.mul_apply] at h1
    rwa [pow_two]
  -- Or `χ.conductor = q` et `d = p * m < p^e * m = q` car `p ≥ 2` et `e ≥ 2` !
  rw [DirichletCharacter.isPrimitive_def] at hprim
  rw [hprim] at hcond_dvd_d
  have hd_lt_q : d < q := by
    rw [← hq_eq]
    have hm_pos : 0 < m := by
      by_contra hm0; push_neg at hm0
      have hm_z : m = 0 := Nat.eq_zero_of_le_zero hm0
      rw [hm_z, mul_zero] at hq_eq
      exact NeZero.ne q hq_eq.symm
    have hp_lt : p ^ 1 < p ^ e := Nat.pow_lt_pow_right hp.one_lt he_ge2
    simpa [d] using Nat.mul_lt_mul_of_pos_right hp_lt hm_pos
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hcond_dvd_d)
    (not_le.mpr hd_lt_q)

/-- **Égalité ponctuelle de réciprocité quadratique (Classe `ℱ₁` : `d₀ ≡ 1 mod 4`)** :
    pour tout `d₀` impair avec `d₀ % 4 = 1` et tout `n` impair positif,
    `jacobiDirichletChar d₀ n = J(d₀ | n)`. -/
theorem jacobiDirichletChar_eq_kronecker_F1 {d₀ n : ℕ} [NeZero d₀]
    (hd_mod : d₀ % 4 = 1) (hn_odd : Odd n) :
    jacobiDirichletChar d₀ (n : ZMod d₀) = (jacobiSym (d₀ : ℤ) n : ℂ) := by
  rw [← Int.cast_natCast n, jacobiDirichletChar_apply_int]
  congr 1
  exact (jacobiSym.quadratic_reciprocity_one_mod_four hd_mod hn_odd).symm

/-- **Égalité ponctuelle de réciprocité quadratique (Classe `ℱ₂` : `d = -d₀`, `d₀ % 4 = 3`)** :
    pour tout `d₀` impair avec `d₀ % 4 = 3` et tout `n` impair positif,
    `jacobiDirichletChar d₀ n = J(-d₀ | n)` (les deux signes `(-1)^((n-1)/2)` s'annulent !). -/
theorem jacobiDirichletChar_eq_kronecker_F2 {d₀ n : ℕ} [NeZero d₀]
    (hd_mod : d₀ % 4 = 3) (hn_odd : Odd n) :
    jacobiDirichletChar d₀ (n : ZMod d₀) = (jacobiSym (-(d₀ : ℤ)) n : ℂ) := by
  rw [← Int.cast_natCast n, jacobiDirichletChar_apply_int]
  congr 1
  have hneg : jacobiSym (-(d₀ : ℤ)) n = jacobiSym (-1) n * jacobiSym (d₀ : ℤ) n := by
    have : (-(d₀ : ℤ)) = (-1) * (d₀ : ℤ) := by ring
    rw [this, jacobiSym.mul_left]
  rw [hneg]
  have hd_odd : Odd d₀ := Nat.odd_iff.mpr (by omega)
  have hqr : jacobiSym (d₀ : ℤ) n = jacobiSym (-1) n * jacobiSym (n : ℤ) d₀ := by
    rw [jacobiSym.quadratic_reciprocity hd_odd hn_odd, pow_mul,
        ZMod.neg_one_pow_div_two_of_three_mod_four hd_mod,
        ← ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn_odd), ← jacobiSym.at_neg_one hn_odd]
  rw [hqr]
  rcases hn_odd with ⟨k, rfl⟩
  -- `J(-1|2k+1) · J(-1|2k+1) = J((-1)·(-1) | 2k+1) = J(1|2k+1) = 1`
  have hsq1 : jacobiSym (-1) (2 * k + 1) * jacobiSym (-1) (2 * k + 1) = 1 := by
    rw [← jacobiSym.mul_left]
    simp [jacobiSym.one_left]
  rw [← mul_assoc, hsq1, one_mul]

/-! ### Partie F : Sens réciproque complet pour conducteur `q` pair (`0 sorry`) -/

/-- Composition de deux `ZMod.castHom` successifs (forme appliquée de `ZMod.castHom_comp`). -/
theorem castHom_castHom {m n d : ℕ} (h₁ : m ∣ n) (h₂ : n ∣ d) (x : ZMod d) :
    ZMod.castHom h₁ (ZMod m) (ZMod.castHom h₂ (ZMod n) x) =
      ZMod.castHom (dvd_trans h₁ h₂) (ZMod m) x := by
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

/-- `cast` interne dans `castHom` : `castHom h₁ (cast x) = castHom (trans) x`. -/
theorem castHom_cast {m n d : ℕ} (h₁ : m ∣ n) (h₂ : n ∣ d) (x : ZMod d) :
    ZMod.castHom h₁ (ZMod m) ((x.cast : ZMod n)) =
      ZMod.castHom (dvd_trans h₁ h₂) (ZMod m) x := by
  have hcast : (x.cast : ZMod n) = ZMod.castHom h₂ (ZMod n) x := rfl
  rw [hcast, ← RingHom.comp_apply, ZMod.castHom_comp]

/-- Évaluation d'un `changeLevel` sur un élément qui est une unité :
    version élémentaire de `changeLevel_eq_cast_of_dvd`. -/
theorem changeLevel_apply_isUnit' {n m : ℕ} (χ : DirichletCharacter ℂ n)
    (hm : n ∣ m) {x : ZMod m} (hx : IsUnit x) :
    (χ.changeLevel hm) x = χ (ZMod.castHom hm (ZMod n) x) := by
  rcases hx with ⟨u, rfl⟩
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ hm u, ZMod.castHom_apply]

/-- `3 ≤ χ.conductor` pour tout caractère de Dirichlet non trivial
    (preuve auto-contenue, calquée sur `PolyVinogradov.three_le_conductor_of_ne_one`). -/
theorem three_le_conductor_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    3 ≤ χ.conductor := by
  have hdvd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hpos : 0 < χ.conductor :=
    Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne q))
  by_contra hlt; push_neg at hlt
  rcases DirichletCharacter.factorsThrough_conductor χ with ⟨hdf, χf, hχf⟩
  apply hne; rw [hχf]
  ext x
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χf hdf x, MulChar.one_apply x.isUnit]
  rw [← ZMod.unitsMap_val hdf x]
  have hf12 : χ.conductor = 1 ∨ χ.conductor = 2 := by omega
  haveI : NeZero χ.conductor := ⟨hpos.ne'⟩
  have hu1 : ZMod.unitsMap hdf x = 1 := by
    have hcard : Fintype.card (ZMod χ.conductor)ˣ = 1 := by
      rw [ZMod.card_units_eq_totient]
      rcases hf12 with h | h <;> rw [h] <;> decide
    exact (Fintype.card_le_one_iff.mp hcard.le) _ _
  rw [hu1, Units.val_one, map_one]

/-- **Critère de conducteur auto-contenu (`0 sorry`)** :
    si `χ : DirichletCharacter ℂ q` vaut `1` sur le noyau de `(ZMod q)ˣ → (ZMod d)ˣ` (`d ∣ q`),
    alors `χ` se factorise modulo `d` (`χ.FactorsThrough d`), donc `χ.conductor ∣ d`.
    Preuve directe via `DirichletCharacter.factorsThrough_iff_ker_unitsMap`. -/
theorem conductor_dvd_of_trivial_on_ker' {q d : ℕ} [NeZero q] [NeZero d] (hdvd : d ∣ q)
    (χ : DirichletCharacter ℂ q)
    (htriv : ∀ u : (ZMod q)ˣ,
      ZMod.castHom hdvd (ZMod d) (u : ZMod q) = 1 → χ (u : ZMod q) = 1) :
    χ.conductor ∣ d := by
  have hfact : χ.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).mpr
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    apply Units.ext
    apply htriv
    rw [ZMod.castHom_apply, ← ZMod.unitsMap_val hdvd u, hu]
    rfl
  exact DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
    ((DirichletCharacter.mem_conductorSet_iff χ).mpr hfact)

/-! ### Étape 1 : Décomposition CRT `q = q₁ * q₂` (`Coprime q₁ q₂`) d'un caractère primitif quadratique -/

/-- Factorisation canonique d'un caractère modulo `q₁ * q₂` (`Coprime q₁ q₂`) en produit
    `χ₁.changeLevel * χ₂.changeLevel`, préservant `χ ^ 2 = 1` et `IsPrimitive`. -/
theorem split_coprime_primitive_quadratic {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂)
    (χ : DirichletCharacter ℂ (q₁ * q₂)) (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    ∃ (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
      χ₁.IsPrimitive ∧ χ₂.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ χ₂ ^ 2 = 1 ∧
      χ = χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁) := by
  haveI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let crt := ZMod.chineseRemainder hcop
  -- Injections canoniques d'unités `e₁ : (ZMod q₁)ˣ →* (ZMod (q₁*q₂))ˣ` et `e₂`
  let e₁ : (ZMod q₁)ˣ →* (ZMod (q₁ * q₂))ˣ :=
    (MonoidHom.inl (ZMod q₁)ˣ (ZMod q₂)ˣ).comp (MonoidHom.id _) |> fun h =>
      (Units.mapEquiv crt.symm.toMulEquiv).toMonoidHom.comp
        (MulEquiv.prodUnits.symm.toMonoidHom.comp h)
  let e₂ : (ZMod q₂)ˣ →* (ZMod (q₁ * q₂))ˣ :=
    (Units.mapEquiv crt.symm.toMulEquiv).toMonoidHom.comp
      (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr (ZMod q₁)ˣ (ZMod q₂)ˣ))
  let χ₁ : DirichletCharacter ℂ q₁ := MulChar.ofUnitHom (χ.toUnitHom.comp e₁)
  let χ₂ : DirichletCharacter ℂ q₂ := MulChar.ofUnitHom (χ.toUnitHom.comp e₂)
  have hχ_eq : χ = χ₁.changeLevel (dvd_mul_right q₁ q₂) *
      χ₂.changeLevel (dvd_mul_left q₂ q₁) := by
    apply MulChar.ext'; intro x
    by_cases hx : IsUnit x
    · rcases hx with ⟨w, rfl⟩
      simp only [MulChar.mul_apply]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) w,
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) w]
      set u₁ : (ZMod q₁)ˣ :=
        Units.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)).toMonoidHom w
      set u₂ : (ZMod q₂)ˣ :=
        Units.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)).toMonoidHom w
      -- Dans `ZMod (q₁ * q₂)`, `w = e₁ u₁ * e₂ u₂` car `crt` est un isomorphisme d'anneaux !
      have hw_split : (w : ZMod (q₁ * q₂)) =
          (e₁ u₁ : ZMod (q₁ * q₂)) * (e₂ u₂ : ZMod (q₁ * q₂)) := by
        apply crt.injective
        rw [map_mul]
        have hc1 : crt (e₁ u₁ : ZMod (q₁ * q₂)) = ((u₁ : ZMod q₁), 1) := by
          show crt (crt.symm ((u₁ : ZMod q₁), 1)) = ((u₁ : ZMod q₁), 1)
          exact crt.apply_symm_apply _
        have hc2 : crt (e₂ u₂ : ZMod (q₁ * q₂)) = (1, (u₂ : ZMod q₂)) := by
          show crt (crt.symm (1, (u₂ : ZMod q₂))) = (1, (u₂ : ZMod q₂))
          exact crt.apply_symm_apply _
        rw [hc1, hc2]
        rw [Prod.ext_iff]
        refine ⟨?_, ?_⟩
        · show ((ZMod.castHom (show q₁.lcm q₂ ∣ q₁ * q₂ by simp [Nat.lcm_dvd_iff])
              (ZMod q₁ × ZMod q₂)) (w : ZMod (q₁ * q₂))).1 = (u₁ : ZMod q₁) * 1
          rw [mul_one, ZMod.castHom_apply, Prod.fst_zmod_cast]
          rfl
        · show ((ZMod.castHom (show q₁.lcm q₂ ∣ q₁ * q₂ by simp [Nat.lcm_dvd_iff])
              (ZMod q₁ × ZMod q₂)) (w : ZMod (q₁ * q₂))).2 = 1 * (u₂ : ZMod q₂)
          rw [one_mul, ZMod.castHom_apply, Prod.snd_zmod_cast]
          rfl
      have h1_val : χ₁ (u₁ : ZMod q₁) = χ (e₁ u₁ : ZMod (q₁ * q₂)) := by
        show (MulChar.ofUnitHom (χ.toUnitHom.comp e₁)) (u₁ : ZMod q₁) =
          χ (e₁ u₁ : ZMod (q₁ * q₂))
        rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
      have h2_val : χ₂ (u₂ : ZMod q₂) = χ (e₂ u₂ : ZMod (q₁ * q₂)) := by
        show (MulChar.ofUnitHom (χ.toUnitHom.comp e₂)) (u₂ : ZMod q₂) =
          χ (e₂ u₂ : ZMod (q₁ * q₂))
        rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
      change χ (w : ZMod (q₁ * q₂)) = χ₁ (u₁ : ZMod q₁) * χ₂ (u₂ : ZMod q₂)
      rw [hw_split, map_mul, ← h1_val, ← h2_val]
    · simp [MulChar.map_nonunit _ hx]
  -- `χ₁ ^ 2 = 1` et `χ₂ ^ 2 = 1`
  have hsq₁ : χ₁ ^ 2 = 1 := by
    apply MulChar.ext'; intro x
    by_cases hx : IsUnit x
    · rcases hx with ⟨u, rfl⟩
      rw [MulChar.one_apply u.isUnit, MulChar.pow_apply_coe]
      have hv : χ₁ (u : ZMod q₁) = χ (e₁ u : ZMod (q₁ * q₂)) := by
        show (MulChar.ofUnitHom (χ.toUnitHom.comp e₁)) (u : ZMod q₁) =
          χ (e₁ u : ZMod (q₁ * q₂))
        rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
      rw [hv, ← MulChar.pow_apply_coe, hsq, MulChar.one_apply (e₁ u).isUnit]
    · simp [MulChar.map_nonunit _ hx]
  have hsq₂ : χ₂ ^ 2 = 1 := by
    apply MulChar.ext'; intro x
    by_cases hx : IsUnit x
    · rcases hx with ⟨u, rfl⟩
      rw [MulChar.one_apply u.isUnit, MulChar.pow_apply_coe]
      have hv : χ₂ (u : ZMod q₂) = χ (e₂ u : ZMod (q₁ * q₂)) := by
        show (MulChar.ofUnitHom (χ.toUnitHom.comp e₂)) (u : ZMod q₂) =
          χ (e₂ u : ZMod (q₁ * q₂))
        rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
      rw [hv, ← MulChar.pow_apply_coe, hsq, MulChar.one_apply (e₂ u).isUnit]
    · simp [MulChar.map_nonunit _ hx]
  -- `χ₁.IsPrimitive` et `χ₂.IsPrimitive` par encadrement `q₁ * q₂ = χ.conductor ≤ f₁ * f₂ ≤ q₁ * q₂`
  set f₁ := χ₁.conductor
  set f₂ := χ₂.conductor
  have hf₁_dvd : f₁ ∣ q₁ := DirichletCharacter.conductor_dvd_level χ₁
  have hf₂_dvd : f₂ ∣ q₂ := DirichletCharacter.conductor_dvd_level χ₂
  have hf₁_le : f₁ ≤ q₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q₁)) hf₁_dvd
  have hf₂_le : f₂ ≤ q₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q₂)) hf₂_dvd
  have hf₁_pos : 0 < f₁ := Nat.pos_of_dvd_of_pos hf₁_dvd (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hf₂_pos : 0 < f₂ := Nat.pos_of_dvd_of_pos hf₂_dvd (Nat.pos_of_ne_zero (NeZero.ne q₂))
  haveI : NeZero f₁ := ⟨hf₁_pos.ne'⟩
  haveI : NeZero f₂ := ⟨hf₂_pos.ne'⟩
  haveI : NeZero (f₁ * f₂) := ⟨(Nat.mul_pos hf₁_pos hf₂_pos).ne'⟩
  have hcond_prod : χ.conductor ∣ f₁ * f₂ := by
    rcases DirichletCharacter.factorsThrough_conductor χ₁ with ⟨hdf₁, ψ₁, hψ₁⟩
    rcases DirichletCharacter.factorsThrough_conductor χ₂ with ⟨hdf₂, ψ₂, hψ₂⟩
    apply DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
    rw [DirichletCharacter.mem_conductorSet_iff]
    refine ⟨mul_dvd_mul hf₁_dvd hf₂_dvd,
      ψ₁.changeLevel (dvd_mul_right f₁ f₂) * ψ₂.changeLevel (dvd_mul_left f₂ f₁), ?_⟩
    apply MulChar.ext'; intro x
    by_cases hx : IsUnit x
    · rcases hx with ⟨u, rfl⟩
      rw [hχ_eq]
      simp only [MulChar.mul_apply, map_mul, hψ₁, hψ₂,
        DirichletCharacter.changeLevel_eq_cast_of_dvd]
      simp only [changeLevel_apply_isUnit' _ _
          (ZMod.isUnit_cast_of_dvd (dvd_mul_right q₁ q₂) u),
        changeLevel_apply_isUnit' _ _
          (ZMod.isUnit_cast_of_dvd (dvd_mul_left q₂ q₁) u),
        changeLevel_apply_isUnit' _ _
          (ZMod.isUnit_cast_of_dvd (mul_dvd_mul hf₁_dvd hf₂_dvd) u),
        castHom_cast hdf₁ (dvd_mul_right q₁ q₂) (↑u),
        castHom_cast hdf₂ (dvd_mul_left q₂ q₁) (↑u),
        castHom_cast (dvd_mul_right f₁ f₂) (mul_dvd_mul hf₁_dvd hf₂_dvd) (↑u),
        castHom_cast (dvd_mul_left f₂ f₁) (mul_dvd_mul hf₁_dvd hf₂_dvd) (↑u)]
      rfl
    · simp [MulChar.map_nonunit _ hx]
  have hq_le_f : q₁ * q₂ ≤ f₁ * f₂ := by
    have hc := Nat.le_of_dvd (Nat.mul_pos hf₁_pos hf₂_pos) hcond_prod
    rwa [(DirichletCharacter.isPrimitive_def _).mp hprim] at hc
  have hf₁_eq : f₁ = q₁ := by nlinarith
  have hf₂_eq : f₂ = q₂ := by nlinarith
  exact ⟨χ₁, χ₂, (DirichletCharacter.isPrimitive_def _).mpr hf₁_eq,
    (DirichletCharacter.isPrimitive_def _).mpr hf₂_eq, hsq₁, hsq₂, hχ_eq⟩

/-! ### Étape 2 : Classification exhaustive des caractères 2-adiques primitifs quadratiques -/

/-- Tout caractère quadratique primitif modulo `4` est égal à `chiNegFour`. -/
theorem eq_chiNegFour_of_primitive_quadratic_four
    (χ : DirichletCharacter ℂ 4) (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    χ = chiNegFour := by
  let u3 : (ZMod 4)ˣ := ⟨3, 3, by decide, by decide⟩
  have hu3_sq : (χ (u3 : ZMod 4)) ^ 2 = 1 := by
    rw [← MulChar.pow_apply_coe, hsq, MulChar.one_apply u3.isUnit]
  rcases sq_eq_one_iff.mp hu3_sq with h1 | hneg1
  · -- Si `χ 3 = 1`, alors `χ = 1`, contredisant `χ.conductor = 4` !
    exfalso
    have hχ1 : χ = 1 := by
      apply MulChar.ext'; intro x; fin_cases x
      · show χ (0 : ZMod 4) = (1 : DirichletCharacter ℂ 4) 0
        exact (MulChar.map_nonunit χ (by decide)).trans
          (MulChar.map_nonunit 1 (by decide)).symm
      · show χ (1 : ZMod 4) = (1 : DirichletCharacter ℂ 4) 1
        rw [map_one, map_one]
      · show χ (2 : ZMod 4) = (1 : DirichletCharacter ℂ 4) 2
        exact (MulChar.map_nonunit χ (by decide)).trans
          (MulChar.map_nonunit 1 (by decide)).symm
      · show χ (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) 3
        exact h1.trans (MulChar.one_apply (by decide)).symm
    have hc := (DirichletCharacter.isPrimitive_def _).mp hprim
    rw [hχ1, DirichletCharacter.conductor_one] at hc
    omega
  · -- Si `χ 3 = -1`, égalité terme à terme sur `ZMod 4` avec `chiNegFour` !
    apply MulChar.ext'; intro x; fin_cases x
    · show χ (0 : ZMod 4) = chiNegFour (0 : ZMod 4)
      exact (MulChar.map_nonunit χ (by decide)).trans
        (MulChar.map_nonunit _ (by decide)).symm
    · show χ (1 : ZMod 4) = chiNegFour (1 : ZMod 4)
      rw [map_one]
      exact (map_one chiNegFour).symm
    · show χ (2 : ZMod 4) = chiNegFour (2 : ZMod 4)
      exact (MulChar.map_nonunit χ (by decide)).trans
        (MulChar.map_nonunit _ (by decide)).symm
    · show χ (3 : ZMod 4) = chiNegFour (3 : ZMod 4)
      exact hneg1.trans chiNegFour_apply_three.symm

/-- Tout caractère quadratique primitif modulo `8` est `chiEight` ou `chiNegEight`
    (les cas `(1, 1)` et `(-1, 1)` sur `(3, 5)` ont conducteur `1` et `4` respectivement). -/
theorem eq_chiEight_or_chiNegEight_of_primitive_quadratic_eight
    (χ : DirichletCharacter ℂ 8) (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    χ = chiEight ∨ χ = chiNegEight := by
  let u3 : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
  let u5 : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
  let u7 : (ZMod 8)ˣ := ⟨7, 7, by decide, by decide⟩
  have h3_sq : (χ (u3 : ZMod 8)) ^ 2 = 1 := by
    rw [← MulChar.pow_apply_coe, hsq, MulChar.one_apply u3.isUnit]
  have h5_sq : (χ (u5 : ZMod 8)) ^ 2 = 1 := by
    rw [← MulChar.pow_apply_coe, hsq, MulChar.one_apply u5.isUnit]
  have h7_eq : χ (7 : ZMod 8) = χ (3 : ZMod 8) * χ (5 : ZMod 8) := by
    have hmul : (7 : ZMod 8) = (3 : ZMod 8) * (5 : ZMod 8) := by decide
    rw [hmul, map_mul]
  -- Si `χ 5 = 1`, alors `χ` est trivial sur `{1, 5} = ker((ZMod 8)ˣ → (ZMod 4)ˣ)`, conducteur `∣ 4` !
  rcases sq_eq_one_iff.mp h5_sq with h5_one | h5_neg
  · exfalso
    haveI : NeZero 4 := ⟨by decide⟩
    have hdvd4 : χ.conductor ∣ 4 := by
      apply conductor_dvd_of_trivial_on_ker' ⟨2, by ring⟩ χ
      intro u hu
      -- `↑u` mod 8 a `val ∈ {1, 3, 5, 7}` ; `castHom` à `ZMod 4` envoie `val` mod 4
      have hcopv : Nat.Coprime (u : ZMod 8).val 8 := ZMod.val_coe_unit_coprime u
      have hlt : (u : ZMod 8).val < 8 := (u : ZMod 8).val_lt
      have huv : (u : ZMod 8) = ((u : ZMod 8).val : ZMod 8) :=
        (ZMod.natCast_zmod_val _).symm
      have hoddv : Odd (u : ZMod 8).val :=
        Nat.coprime_two_left.mp
          ((hcopv.coprime_dvd_right (show (2 : ℕ) ∣ 8 by decide)).symm)
      obtain ⟨k, hk⟩ := hoddv
      have hval4 : (u : ZMod 8).val = 1 ∨ (u : ZMod 8).val = 3 ∨
          (u : ZMod 8).val = 5 ∨ (u : ZMod 8).val = 7 := by omega
      rw [huv] at hu ⊢
      rcases hval4 with h1v | h3v | h5v | h7v
      · rw [h1v] at hu ⊢; simp
      · rw [h3v] at hu ⊢; rw [map_natCast] at hu; exact absurd hu (by decide)
      · rw [h5v] at hu ⊢; simpa using h5_one
      · rw [h7v] at hu ⊢; rw [map_natCast] at hu; exact absurd hu (by decide)
    rw [(DirichletCharacter.isPrimitive_def _).mp hprim] at hdvd4
    exact absurd (Nat.le_of_dvd (by omega) hdvd4) (by omega)
  · -- Donc nécessairement `χ 5 = -1` ! On distingue selon `χ 3 ∈ {1, -1}` :
    rcases sq_eq_one_iff.mp h3_sq with h3_one | h3_neg
    · -- `(χ 3, χ 5) = (1, -1)` => `χ 7 = -1` => `χ = chiNegEight`
      right
      have h3_c : chiNegEight (3 : ZMod 8) = 1 := by
        show MulChar.ofUnitHom chiNegEightUnitsHom
            ((⟨3, 3, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = 1
        rw [MulChar.ofUnitHom_coe]
        have he : chiNegEightUnitsHom
            (⟨3, 3, by decide, by decide⟩ : (ZMod 8)ˣ) = (1 : ℂˣ) := by
          simp only [chiNegEightUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk]
          split_ifs with h
          · rfl
          · exact absurd (Or.inr trivial) h
        rw [he]; rfl
      have h7_c : chiNegEight (7 : ZMod 8) = -1 := by
        have hm : (7 : ZMod 8) = (3 : ZMod 8) * (5 : ZMod 8) := by decide
        rw [hm, map_mul, h3_c, chiNegEight_apply_five]; ring
      apply MulChar.ext'; intro x; fin_cases x
      · show χ (0 : ZMod 8) = chiNegEight (0 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (1 : ZMod 8) = chiNegEight (1 : ZMod 8)
        rw [map_one, map_one]
      · show χ (2 : ZMod 8) = chiNegEight (2 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (3 : ZMod 8) = chiNegEight (3 : ZMod 8)
        exact h3_one.trans h3_c.symm
      · show χ (4 : ZMod 8) = chiNegEight (4 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (5 : ZMod 8) = chiNegEight (5 : ZMod 8)
        exact h5_neg.trans chiNegEight_apply_five.symm
      · show χ (6 : ZMod 8) = chiNegEight (6 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (7 : ZMod 8) = chiNegEight (7 : ZMod 8)
        rw [h7_eq, h3_one, h5_neg, h7_c]; ring
    · -- `(χ 3, χ 5) = (-1, -1)` => `χ 7 = 1` => `χ = chiEight`
      left
      have h3_c : chiEight (3 : ZMod 8) = -1 := by
        show MulChar.ofUnitHom chiEightUnitsHom
            ((⟨3, 3, by decide, by decide⟩ : (ZMod 8)ˣ) : ZMod 8) = -1
        rw [MulChar.ofUnitHom_coe]
        have he : chiEightUnitsHom
            (⟨3, 3, by decide, by decide⟩ : (ZMod 8)ˣ) = (-1 : ℂˣ) := by
          simp only [chiEightUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk]
          split_ifs with h
          · exact absurd h (by decide)
          · rfl
        rw [he]; rfl
      have h7_c : chiEight (7 : ZMod 8) = 1 := by
        have hm : (7 : ZMod 8) = (3 : ZMod 8) * (5 : ZMod 8) := by decide
        rw [hm, map_mul, h3_c, chiEight_apply_five]; ring
      apply MulChar.ext'; intro x; fin_cases x
      · show χ (0 : ZMod 8) = chiEight (0 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (1 : ZMod 8) = chiEight (1 : ZMod 8)
        rw [map_one, map_one]
      · show χ (2 : ZMod 8) = chiEight (2 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (3 : ZMod 8) = chiEight (3 : ZMod 8)
        exact h3_neg.trans h3_c.symm
      · show χ (4 : ZMod 8) = chiEight (4 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (5 : ZMod 8) = chiEight (5 : ZMod 8)
        exact h5_neg.trans chiEight_apply_five.symm
      · show χ (6 : ZMod 8) = chiEight (6 : ZMod 8)
        rw [MulChar.map_nonunit χ (by decide), MulChar.map_nonunit _ (by decide)]
      · show χ (7 : ZMod 8) = chiEight (7 : ZMod 8)
        rw [h7_eq, h3_neg, h5_neg, h7_c]; ring

/-- **Classification 2-adique complète (`a ≥ 1`)** : si `χ` mod `2^a` est quadratique primitif,
    alors `a = 2` (`chiNegFour`) ou `a = 3` (`chiEight` ou `chiNegEight`). -/
theorem two_pow_primitive_quadratic_trichotomy {a : ℕ} (ha1 : 1 ≤ a)
    (χ : DirichletCharacter ℂ (2 ^ a)) (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    (∃ h : (2:ℕ) ^ a = 4, h ▸ χ = chiNegFour) ∨
    (∃ h : (2:ℕ) ^ a = 8, h ▸ χ = chiEight ∨ h ▸ χ = chiNegEight) := by
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  -- `a ≠ 1` car conducteur `≥ 3` pour tout caractère non principal (`2^1 = 2 < 3`)
  have ha_ne1 : a ≠ 1 := by
    rintro rfl
    have hc := (DirichletCharacter.isPrimitive_def _).mp hprim
    have hne1 : χ ≠ 1 := by
      intro h1; rw [h1, DirichletCharacter.conductor_one] at hc; omega
    have h3 := three_le_conductor_of_ne_one hne1
    omega
  -- `a ≤ 3` car pour `a ≥ 3`, `quadratic_char_trivial_on_one_mod_eight` donne `χ.conductor ∣ 8` !
  have ha_le3 : a ≤ 3 := by
    by_contra hgt; push_neg at hgt
    haveI : NeZero 8 := ⟨by decide⟩
    have hdvd8 : χ.conductor ∣ 8 := by
      have h8_dvd : 8 ∣ 2 ^ a := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl]
        exact pow_dvd_pow 2 (by omega)
      apply conductor_dvd_of_trivial_on_ker' h8_dvd χ
      intro u hu
      have h8z : (8 : ℤ) ∣ (((u : ZMod (2 ^ a)).val : ℤ) - 1) := by
        have hval : (((u : ZMod (2 ^ a)).val : ℤ) : ZMod 8) = 1 := by
          have h2 := hu
          rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h2
          exact_mod_cast h2
        have h0 : (((u : ZMod (2 ^ a)).val : ℤ) - (1 : ℤ) : ZMod 8) = 0 := by
          rw [hval, Int.cast_one, sub_self]
        rw [← Int.cast_sub] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      simpa [ZMod.natCast_zmod_val] using
        quadratic_char_trivial_on_one_mod_eight (by omega : 3 ≤ a) χ hsq h8z
    rw [(DirichletCharacter.isPrimitive_def _).mp hprim] at hdvd8
    have hpos8 : (0:ℕ) < 8 := by norm_num
    have hle8 : 2 ^ a ≤ 8 := Nat.le_of_dvd hpos8 hdvd8
    have h4le : (4:ℕ) ≤ a := by omega
    have h16 : (2:ℕ) ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h4le
    norm_num at h16
    omega
  -- Il ne reste que `a = 2` ou `a = 3` !
  have ha23 : a = 2 ∨ a = 3 := by omega
  rcases ha23 with rfl | rfl
  · left; exact ⟨rfl, eq_chiNegFour_of_primitive_quadratic_four χ hprim hsq⟩
  · right; exact ⟨rfl, eq_chiEight_or_chiNegEight_of_primitive_quadratic_eight χ hprim hsq⟩

/-! ### Étape 3 : Unicité impaire (`χ_odd = jacobiDirichletChar d₀`) et recollement pair final -/

/-- Unicité sur un premier impair `p` : `(ZMod p)ˣ` étant cyclique, tout caractère quadratique
    primitif modulo `p` coïncide avec `jacobiDirichletChar p`. -/
lemma eq_jacobiDirichletChar_of_odd_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ p) (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    χ = jacobiDirichletChar p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  -- Un caractère quadratique non trivial envoie nécessairement le générateur `g` sur `-1`
  have hval_gen : ∀ ψ : DirichletCharacter ℂ p, ψ.IsPrimitive → ψ ^ 2 = 1 →
      ψ (g : ZMod p) = -1 := by
    intro ψ hψ_prim hψ_sq
    have hg2 : (ψ (g : ZMod p)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, hψ_sq, MulChar.one_apply g.isUnit]
    rcases sq_eq_one_iff.mp hg2 with hg1 | hg_neg1
    · exfalso
      have hψ1 : ψ = 1 := by
        apply MulChar.ext'; intro x
        by_cases hx : IsUnit x
        · rcases hx with ⟨u, rfl⟩
          rw [MulChar.one_apply u.isUnit]
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen u)
          change (ψ.toUnitHom (g ^ k) : ℂ) = 1
          rw [map_zpow]
          have hg_unit : ψ.toUnitHom g = 1 := Units.ext hg1
          rw [hg_unit, one_zpow]
          rfl
        · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]
      have hc := (DirichletCharacter.isPrimitive_def _).mp hψ_prim
      rw [hψ1, DirichletCharacter.conductor_one] at hc
      exact hp.ne_one hc.symm
    · exact hg_neg1
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  have hjac_prim : (jacobiDirichletChar p).IsPrimitive :=
    jacobiDirichletChar_isPrimitive hp.one_lt hodd_p hp.squarefree
  have hjac_sq : (jacobiDirichletChar p) ^ 2 = 1 := by
    apply MulChar.ext'; intro x
    by_cases hx : IsUnit x
    · rcases hx with ⟨u, rfl⟩
      rw [MulChar.one_apply u.isUnit, MulChar.pow_apply_coe]
      have hcop : Nat.Coprime (u : ZMod p).val p := ZMod.val_coe_unit_coprime u
      have hj1 := jacobiSym.sq_one (a := ((u : ZMod p).val : ℤ)) (b := p) hcop
      have happ := jacobiDirichletChar_apply_int p ((u : ZMod p).val : ℤ)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at happ
      rw [happ]; exact_mod_cast hj1
    · simp [MulChar.map_nonunit _ hx]
  have heq_g : χ.toUnitHom g = (jacobiDirichletChar p).toUnitHom g :=
    Units.ext ((hval_gen χ hprim hsq).trans (hval_gen _ hjac_prim hjac_sq).symm)
  apply MulChar.ext'; intro x
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen u)
    change (χ.toUnitHom (g ^ k) : ℂ) = ((jacobiDirichletChar p).toUnitHom (g ^ k) : ℂ)
    rw [map_zpow, map_zpow, heq_g]
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]

/-- **Unicité impaire globale (`0 sorry`)** : pour tout `d₀` impair (y compris `d₀ = 1`),
    tout caractère quadratique primitif `χ` modulo `d₀` est sans carré et égal à
    `jacobiDirichletChar d₀`. -/
theorem eq_jacobiDirichletChar_of_odd_primitive_quadratic {d₀ : ℕ} [NeZero d₀]
    (hodd : Odd d₀) (χ : DirichletCharacter ℂ d₀)
    (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    Squarefree d₀ ∧ χ = jacobiDirichletChar d₀ := by
  have hsf : Squarefree d₀ := squarefree_of_isPrimitive_quadratic_odd hodd χ hprim hsq
  refine ⟨hsf, ?_⟩
  -- Cas `d₀ = 1` traité directement via `Subsingleton (ZMod 1)` (sans `subst`,
  -- qui échouerait sur l'argument `NeZero` interne de `jacobiDirichletChar`).
  by_cases hd1 : d₀ = 1
  · haveI : Subsingleton (ZMod d₀) := ZMod.subsingleton_iff.mpr hd1
    apply MulChar.ext'; intro x
    have hx1 : x = 1 := Subsingleton.elim x 1
    rw [hx1, map_one, map_one]
  · -- Récurrence forte sur `d₀` sans carré impair.
    -- On revert manuellement les hypothèses (y compris l'instance `NeZero`,
    -- argument interne de `jacobiDirichletChar`) pour un motive correct.
    rename_i hN0
    revert hd1 hsf hsq hprim χ hodd hN0
    induction d₀ using Nat.strong_induction_on with
    | h n ih =>
      intro hN hodd χ hprim hsq hsf hd1
      revert hN
      obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨m, rfl⟩ := hp_dvd
      intro hN
      haveI := hN
      haveI : NeZero p := ⟨hp.ne_zero⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by
        rw [hm0, mul_zero] at hodd; exact absurd hodd (by simp))
      haveI : NeZero m := ⟨hm_pos.ne'⟩
      have hcop_pm : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p (mul_dvd_mul_left p hpm)))
      have hp_ne2 : p ≠ 2 := by
        rintro rfl; rcases hodd with ⟨k, hk⟩; omega
      have hodd_m : Odd m := by
        by_contra hne_m
        rcases Nat.not_odd_iff_even.mp hne_m with ⟨t, ht⟩
        rcases hodd with ⟨k, hk⟩
        rw [ht, mul_add] at hk
        omega
      have hsf_m : Squarefree m := hsf.of_mul_right
      obtain ⟨χ_p, χ_m, hp_prim, hm_prim, hp_sq, hm_sq, hsplit⟩ :=
        split_coprime_primitive_quadratic hcop_pm χ hprim hsq
      have hχp_eq := eq_jacobiDirichletChar_of_odd_prime hp hp_ne2 χ_p hp_prim hp_sq
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      have hχm_eq : χ_m = jacobiDirichletChar m := by
        by_cases hm1 : m = 1
        · haveI : Subsingleton (ZMod m) := ZMod.subsingleton_iff.mpr hm1
          apply MulChar.ext'; intro x
          have hx1 : x = 1 := Subsingleton.elim x 1
          rw [hx1, map_one, map_one]
        · exact ih m hm_lt hodd_m χ_m hm_prim hm_sq hsf_m hm1
      rw [hsplit, hχp_eq, hχm_eq]
      -- Multiplicativité `jacobiSym x (p * m) = jacobiSym x p * jacobiSym x m`
      apply MulChar.ext'; intro x
      have hx_nat : x = ((x.val : ℤ) : ZMod (p * m)) := by
        simp [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hx_nat, jacobiDirichletChar_apply_int, jacobiSym.mul_right]
      by_cases hux : IsUnit ((x.val : ℤ) : ZMod (p * m))
      · simp only [MulChar.mul_apply,
          changeLevel_apply_isUnit' _ _ hux]
        have hcast_p : ZMod.castHom (dvd_mul_right p m) (ZMod p)
            ((x.val : ℤ) : ZMod (p * m)) = ((x.val : ℤ) : ZMod p) := by simp
        have hcast_m : ZMod.castHom (dvd_mul_left m p) (ZMod m)
            ((x.val : ℤ) : ZMod (p * m)) = ((x.val : ℤ) : ZMod m) := by simp
        rw [hcast_p, hcast_m, jacobiDirichletChar_apply_int,
          jacobiDirichletChar_apply_int]
        push_cast; rfl
      · rw [MulChar.map_nonunit _ hux]
        have hncop : ¬ Nat.Coprime x.val (p * m) := by
          intro hc; exact hux (by simpa [Int.cast_natCast] using
            ((ZMod.isUnit_iff_coprime x.val (p * m)).mpr hc))
        have hj0 : jacobiSym (x.val : ℤ) (p * m) = 0 :=
          jacobiSym.eq_zero_iff_not_coprime.mpr (by
            have h : (x.val : ℤ).gcd (p * m) ≠ 1 := by
              simpa only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast,
                Nat.coprime_iff_gcd_eq_one] using hncop
            exact h)
        rw [← jacobiSym.mul_right]
        show (0 : ℂ) = ↑(jacobiSym ((x.val : ℤ)) (p * m))
        rw [hj0, Int.cast_zero]

/-- **Théorème réciproque complet pour conducteur `q` pair (`0 sorry`)** :
    tout caractère de Dirichlet quadratique primitif `χ` de niveau pair `q` est de la forme
    `chiNegFour * χ_{d₀}` (`q = 4 * d₀`), `chiEight * χ_{d₀}` (`q = 8 * d₀`), ou
    `chiNegEight * χ_{d₀}` (`q = 8 * d₀`) pour un unique entier `d₀` impair sans carré. -/
theorem even_primitive_quadratic_classification {q : ℕ} [NeZero q]
    (heven : Even q) (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    ∃ (d₀ : ℕ) (_ : NeZero d₀), Odd d₀ ∧ Squarefree d₀ ∧
      ((∃ hq : 4 * d₀ = q,
          hq ▸ (chiNegFour.changeLevel (dvd_mul_right 4 d₀) *
                (jacobiDirichletChar d₀).changeLevel (dvd_mul_left d₀ 4)) = χ) ∨
       (∃ hq : 8 * d₀ = q, hq ▸ classCharF5 d₀ = χ) ∨
       (∃ hq : 8 * d₀ = q, hq ▸ classCharF6 d₀ = χ)) := by
  -- Factorisation 2-adique `q = 2^a * d₀` avec `a ≥ 1`, `Odd d₀`, `Coprime (2^a) d₀`
  set a := q.factorization 2
  have ha1 : 1 ≤ a := by
    rcases heven with ⟨k, hk⟩
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne q)).mp
      ⟨k, by rw [pow_one, two_mul, ← hk]⟩
  have h2a_dvd : 2 ^ a ∣ q := Nat.ordProj_dvd q 2
  set d₀ := q / 2 ^ a
  have hq_eq : 2 ^ a * d₀ = q := Nat.mul_div_cancel' h2a_dvd
  have hcop₂ : Nat.Coprime 2 d₀ := Nat.coprime_ordCompl Nat.prime_two (NeZero.ne q)
  have hcop : Nat.Coprime (2 ^ a) d₀ := (Nat.coprime_pow_left_iff ha1 2 d₀).mpr hcop₂
  have hd0_pos : 0 < d₀ := by
    by_contra h0; push_neg at h0
    have hz : d₀ = 0 := Nat.eq_zero_of_le_zero h0
    rw [hz, mul_zero] at hq_eq
    exact NeZero.ne q hq_eq.symm
  haveI : NeZero d₀ := ⟨hd0_pos.ne'⟩
  haveI : NeZero (2 ^ a) := ⟨pow_ne_zero a two_ne_zero⟩
  have hodd_d0 : Odd d₀ := Nat.coprime_two_left.mp hcop₂
  -- Libération des liaisons `let` puis substitution `q := 2^a * d₀` :
  -- `χ` passe directement au niveau `2^a * d₀` (évite tout transport `▸`
  -- de `IsPrimitive`, non réductible).
  clear_value a d₀
  subst hq_eq
  obtain ⟨χ₂, χ_odd, h2_prim, hodd_prim, h2_sq, hodd_sq, hsplit⟩ :=
    split_coprime_primitive_quadratic hcop χ hprim hsq
  obtain ⟨hsf_d0, hχ_odd_eq⟩ :=
    eq_jacobiDirichletChar_of_odd_primitive_quadratic hodd_d0 χ_odd hodd_prim hodd_sq
  refine ⟨d₀, inferInstance, hodd_d0, hsf_d0, ?_⟩
  -- Application de la trichotomie 2-adique (`a = 2` ou `a = 3`)
  rcases two_pow_primitive_quadratic_trichotomy ha1 χ₂ h2_prim h2_sq with
    ⟨h4, hχ2_4⟩ | ⟨h8, hχ2⟩
  · -- Cas `a = 2` (`q = 4 * d₀`, `χ₂ = chiNegFour`)
    have ha2 : a = 2 := Nat.pow_right_injective (by norm_num) h4
    subst ha2
    have hχ2_4' : χ₂ = chiNegFour := by
      have hrfl : h4 = (rfl : (2:ℕ) ^ 2 = 4) := Subsingleton.elim _ _
      rw [hrfl] at hχ2_4
      exact hχ2_4
    left
    refine ⟨rfl, ?_⟩
    rw [hsplit, hχ2_4', hχ_odd_eq]
  · -- Cas `a = 3` (`q = 8 * d₀`, `χ₂ = chiEight` ou `chiNegEight`)
    have ha3 : a = 3 := Nat.pow_right_injective (by norm_num) h8
    subst ha3
    have hχ2_8' : χ₂ = chiEight ∨ χ₂ = chiNegEight := by
      have hrfl : h8 = (rfl : (2:ℕ) ^ 3 = 8) := Subsingleton.elim _ _
      rw [hrfl] at hχ2
      exact hχ2
    rcases hχ2_8' with hc8 | hneg8
    · right; left
      refine ⟨rfl, ?_⟩
      rw [hsplit, hc8, hχ_odd_eq]
      rfl
    · right; right
      refine ⟨rfl, ?_⟩
      rw [hsplit, hneg8, hχ_odd_eq]
      rfl

end KroneckerBridge

/-! ### J.2 : `PolyVinogradov` (borne C = 2 auto-contenue) -/
namespace PolyVinogradov

open scoped ArithmeticFunction
/-- Identité exacte de norme : `‖1 - exp(-2iα)‖ = 2 * sin α` pour `α ∈ [0, π]`. -/
lemma norm_one_sub_exp_neg_two_mul_I {α : ℝ} (h0 : 0 ≤ α) (hpi : α ≤ Real.pi) :
    ‖(1 : ℂ) - Complex.exp (-(2 * α : ℝ) * Complex.I)‖ = 2 * Real.sin α := by
  have hsin_nonneg : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hexp : Complex.exp (-(2 * α : ℝ) * Complex.I) =
      (Real.cos (2 * α) : ℂ) - (Real.sin (2 * α) : ℂ) * Complex.I := by
    have h1 := Complex.exp_mul_I (-(2 * α : ℝ))
    simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg, mul_assoc] using h1
  rw [hexp]
  have hre : ((1 : ℂ) - ((Real.cos (2 * α) : ℂ) - (Real.sin (2 * α) : ℂ) * Complex.I)).re =
      1 - Real.cos (2 * α) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero]
  have him : ((1 : ℂ) - ((Real.cos (2 * α) : ℂ) - (Real.sin (2 * α) : ℂ) * Complex.I)).im =
      Real.sin (2 * α) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, mul_zero, add_zero, zero_sub, neg_neg]
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  have htrig : (1 - Real.cos (2 * α)) ^ 2 + (Real.sin (2 * α)) ^ 2 = (2 * Real.sin α) ^ 2 := by
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have hcs := Real.cos_sq_add_sin_sq α
    nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
  rw [htrig, Real.sqrt_sq (by linarith)]

/-- Borne géométrique uniforme : pour `1 ≤ a ≤ q - 1` et tout `N : ℕ`,
    `‖∑_{n < N} exp(-2πi a n / q)‖ ≤ (sin (π a / q))⁻¹`. -/
theorem norm_geom_sum_exp_le_inv_sin {q a : ℕ} (ha1 : 1 ≤ a) (haq : a < q) (N : ℕ) :
    ‖∑ n ∈ range N, Complex.exp (-(2 * Real.pi * a * n / q : ℝ) * Complex.I)‖ ≤
      (Real.sin (Real.pi * a / q))⁻¹ := by
  set α : ℝ := Real.pi * a / q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hq_pos
  have hα_lt_pi : α < Real.pi := by
    rw [div_lt_iff₀ hq_pos]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr haq) Real.pi_pos
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  let z : ℂ := Complex.exp (-(2 * α : ℝ) * Complex.I)
  have hsum_eq : ∑ n ∈ range N, Complex.exp (-(2 * Real.pi * a * n / q : ℝ) * Complex.I) =
      ∑ n ∈ range N, z ^ n := by
    refine sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast [α]; ring
  rw [hsum_eq]
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    have hnorm0 : ‖(1 : ℂ) - z‖ = 0 := by simp [hz1]
    rw [norm_one_sub_exp_neg_two_mul_I (le_of_lt hα_pos) (le_of_lt hα_lt_pi)] at hnorm0
    linarith
  rw [geom_sum_eq hz_ne1, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 1 ^ N + 1 := by
          have hnz : ‖z‖ = 1 := by
            simpa [z, mul_comm] using Complex.norm_exp_ofReal_mul_I (-(2 * α))
          rw [hnz]
      _ = 2 := by norm_num
  have hden : ‖z - 1‖ = 2 * Real.sin α := by
    rw [norm_sub_rev]
    exact norm_one_sub_exp_neg_two_mul_I (le_of_lt hα_pos) (le_of_lt hα_lt_pi)
  rw [hden, div_le_iff₀ (by linarith)]
  calc ‖z ^ N - 1‖ ≤ 2 := hnum
    _ = (Real.sin α)⁻¹ * (2 * Real.sin α) := by field_simp [ne_of_gt hsin_pos]

/-- Borne de Jordan + série harmonique : pour tout `q ≥ 3`,
    `∑_{a = 1}^{q / 2} (sin (π a / q))⁻¹ ≤ q * Real.log q`. -/
theorem sum_inv_sin_le_mul_log {q : ℕ} (hq : 3 ≤ q) :
    ∑ a ∈ Icc 1 (q / 2), (Real.sin (Real.pi * a / q))⁻¹ ≤ (q : ℝ) * Real.log q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hstep1 : ∑ a ∈ Icc 1 (q / 2), (Real.sin (Real.pi * a / q))⁻¹ ≤
      ((q : ℝ) / 2) * ∑ a ∈ Icc 1 (q / 2), (a : ℝ)⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [mem_Icc] at ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hθ_nonneg : 0 ≤ Real.pi * a / q := by positivity
    have hθ_le : Real.pi * a / q ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hq_pos two_pos]
      have h2a : (2 * a : ℕ) ≤ q := by omega
      have h2a_r : (2 : ℝ) * a ≤ q := by exact_mod_cast h2a
      nlinarith [Real.pi_pos]
    -- Inégalité de Jordan : `(2 / π) * θ ≤ sin θ`
    have hjordan : 2 / Real.pi * (Real.pi * a / q) ≤ Real.sin (Real.pi * a / q) :=
      Real.mul_le_sin hθ_nonneg hθ_le
    have hsimp : 2 / Real.pi * (Real.pi * a / q) = (2 * a : ℝ) / q := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hsimp] at hjordan
    have hpos_lhs : 0 < (2 * a : ℝ) / q := by positivity
    have hinv := inv_anti₀ hpos_lhs hjordan
    calc (Real.sin (Real.pi * a / q))⁻¹ ≤ ((2 * a : ℝ) / q)⁻¹ := hinv
      _ = ((q : ℝ) / 2) * (a : ℝ)⁻¹ := by field_simp [ne_of_gt ha_pos, ne_of_gt hq_pos]
  -- Série harmonique : `∑_{a=1}^{q/2} 1/a ≤ 1 + log (q/2) ≤ 2 * log q` pour `q ≥ 3`
  have hharm : ∑ a ∈ Icc 1 (q / 2), (a : ℝ)⁻¹ ≤ 2 * Real.log q := by
    have h_eq : (∑ a ∈ Icc 1 (q / 2), (a : ℝ)⁻¹) = (harmonic (q / 2) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [h_eq]
    have h1 := harmonic_le_one_add_log (q / 2)
    have hq2_le : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
      rw [le_div_iff₀ two_pos]
      have : (q / 2) * 2 ≤ q := Nat.div_mul_le_self q 2
      exact_mod_cast this
    have hq2_pos : (0 : ℝ) < (q / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log ((q : ℝ) / 2) :=
      Real.log_le_log hq2_pos hq2_le
    have hlog_div : Real.log ((q : ℝ) / 2) = Real.log q - Real.log 2 :=
      Real.log_div (ne_of_gt hq_pos) two_ne_zero
    have hlog3 : (1 : ℝ) ≤ Real.log q := by
      have hexp : Real.exp 1 ≤ q := by
        have h := Real.exp_one_lt_d9
        have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hexp
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    linarith
  calc ∑ a ∈ Icc 1 (q / 2), (Real.sin (Real.pi * a / q))⁻¹
      ≤ ((q : ℝ) / 2) * ∑ a ∈ Icc 1 (q / 2), (a : ℝ)⁻¹ := hstep1
    _ ≤ ((q : ℝ) / 2) * (2 * Real.log q) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (q : ℝ) * Real.log q := by ring


/-- Symétrie `b ↦ q - b` sur `[1, q - 1]` :
    `∑_{a = 1}^{q - 1} (sin (π a / q))⁻¹ ≤ 2 * q * log q` pour tout `q ≥ 3`. -/
theorem sum_inv_sin_full_le {q : ℕ} (hq : 3 ≤ q) :
    ∑ a ∈ Icc 1 (q - 1), (Real.sin (Real.pi * a / q))⁻¹ ≤ 2 * (q : ℝ) * Real.log q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  -- Partition `Icc 1 (q - 1) = Icc 1 (q / 2) ∪ Icc (q / 2 + 1) (q - 1)`
  have hsplit : Icc 1 (q - 1) = Icc 1 (q / 2) ∪ Icc (q / 2 + 1) (q - 1) := by
    ext a; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (q / 2)) (Icc (q / 2 + 1) (q - 1)) := by
    rw [disjoint_left]; intro a h1 h2; rw [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  -- La seconde moitié s'injecte dans `Icc 1 ((q - 1) / 2) ⊆ Icc 1 (q / 2)` via `b ↦ q - b`
  have hhalf2 : ∑ b ∈ Icc (q / 2 + 1) (q - 1), (Real.sin (Real.pi * b / q))⁻¹ ≤
      ∑ a ∈ Icc 1 (q / 2), (Real.sin (Real.pi * a / q))⁻¹ := by
    have hbij : ∑ b ∈ Icc (q / 2 + 1) (q - 1), (Real.sin (Real.pi * b / q))⁻¹ =
        ∑ a ∈ Icc 1 ((q - 1) / 2), (Real.sin (Real.pi * a / q))⁻¹ := by
      refine sum_bij (fun b _ => q - b) ?_ ?_ ?_ ?_
      · intro b hb; rw [mem_Icc] at hb ⊢; omega
      · intro b₁ hb₁ b₂ hb₂ h; rw [mem_Icc] at hb₁ hb₂; omega
      · intro a ha; rw [mem_Icc] at ha
        refine ⟨q - a, ?_, by omega⟩
        rw [mem_Icc]; omega
      · intro b hb; rw [mem_Icc] at hb
        congr 1
        have hcast : ((q - b : ℕ) : ℝ) = (q : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
        have hpi : Real.pi * ((q - b : ℕ) : ℝ) / q = Real.pi - Real.pi * b / q := by
          rw [hcast]; field_simp [ne_of_gt hq_pos]
        rw [hpi, Real.sin_pi_sub]
    rw [hbij]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro a ha; rw [mem_Icc] at ha ⊢; omega
    · intro a ha _
      rw [mem_Icc] at ha
      have hpos : 0 < Real.sin (Real.pi * a / q) := by
        refine Real.sin_pos_of_pos_of_lt_pi
          (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) hq_pos) ?_
        rw [div_lt_iff₀ hq_pos]
        have ha_lt : (a : ℝ) < q := by exact_mod_cast (by omega : a < q)
        nlinarith [Real.pi_pos]
      exact inv_nonneg.mpr (le_of_lt hpos)
  have h1 := sum_inv_sin_le_mul_log hq
  linarith

/-- Périodicité et annulation sur les périodes complètes : pour `χ ≠ 1` modulo `q ≥ 1`
    et tout `M : ℕ`, `∑_{n < M} χ(n) = ∑_{n < M % q} χ(n)`. -/
theorem char_sum_range_mod {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (M : ℕ) :
    ∑ n ∈ range M, χ (n : ZMod q) = ∑ n ∈ range (M % q), χ (n : ZMod q) := by
  have hdiv := (Nat.div_add_mod M q).symm
  -- Récurrence sur le quotient `k = M / q`
  have hperiod : ∀ k r : ℕ, ∑ n ∈ range (q * k + r), χ (n : ZMod q) =
      ∑ n ∈ range r, χ (n : ZMod q) := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      have hrew : q * (k + 1) + r = (q * k + r) + q := by ring
      rw [hrew, sum_range_add, ih]
      -- La somme sur `[q*k+r, q*k+r+q)` parcourt tout `ZMod q`, donc vaut `0` !
      have hfull : ∑ x ∈ range q, χ (((q * k + r + x : ℕ) : ZMod q)) = 0 := by
        have hbij : ∑ x ∈ range q, χ (((q * k + r + x : ℕ) : ZMod q)) =
            ∑ z : ZMod q, χ z := by
          refine sum_bij (fun x _ => ((q * k + r + x : ℕ) : ZMod q))
            (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro x₁ hx₁ x₂ hx₂ heq
            rw [mem_range] at hx₁ hx₂
            push_cast at heq
            have hsub := add_left_cancel heq
            have hv := congr_arg ZMod.val hsub
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx₁,
              Nat.mod_eq_of_lt hx₂] at hv
          · intro z _
            let x := (z - ((q * k + r : ℕ) : ZMod q)).val
            refine ⟨x, mem_range.mpr (ZMod.val_lt _), ?_⟩
            push_cast
            simp [x, ZMod.natCast_zmod_val]
        rw [hbij]
        exact MulChar.sum_eq_zero_of_ne_one hne
      rw [hfull, add_zero]
  conv_lhs => rw [hdiv]
  exact hperiod (M / q) (M % q)

/-- **Corollaire Jutila pour `Y ≥ X` depuis Pólya–Vinogradov uniforme (`C = 2`, `0 sorry`)** :
    si chaque caractère de `F` (`|F| ≤ 2X`) vérifie `‖S(χ)‖ ≤ 2 * √X * log X`,
    alors pour tout `X ≥ 3`, `Y ≥ X` et `m > 0` :
    `∑_{χ ∈ F} ‖S(χ)‖^(2m) ≤ (2 * 4^m) * X * Y^m * (log X)^(2m)`. -/
theorem jutila_prim_large_Y_of_pv {α : Type*} (F : Finset α) (S : α → ℂ)
    {X Y m : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) (hm : 0 < m)
    (hcard : (F.card : ℝ) ≤ 2 * X)
    (hpv : ∀ χ ∈ F, ‖S χ‖ ≤ 2 * Real.sqrt X * Real.log X) :
    ∑ χ ∈ F, ‖S χ‖ ^ (2 * m) ≤
      (2 * (4 : ℝ) ^ m) * X * Y ^ m * (Real.log X) ^ (2 * m) := by
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hrhs_pos : 0 ≤ 2 * Real.sqrt X * Real.log X := by positivity
  have hsum : ∑ χ ∈ F, ‖S χ‖ ^ (2 * m) ≤
      (F.card : ℝ) * (2 * Real.sqrt X * Real.log X) ^ (2 * m) := by
    calc ∑ χ ∈ F, ‖S χ‖ ^ (2 * m)
        ≤ ∑ _χ ∈ F, (2 * Real.sqrt X * Real.log X) ^ (2 * m) :=
          sum_le_sum fun χ hχ => Real.rpow_le_rpow (norm_nonneg _) (hpv χ hχ) (by positivity)
      _ = (F.card : ℝ) * (2 * Real.sqrt X * Real.log X) ^ (2 * m) := by
          rw [sum_const, nsmul_eq_mul]
  -- Simplification `(2 * √X * log X)^(2m) = 4^m * X^m * (log X)^(2m)`
  have hpow : (2 * Real.sqrt X * Real.log X) ^ (2 * m) =
      (4 : ℝ) ^ m * X ^ m * (Real.log X) ^ (2 * m) := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hlog_pos),
        Real.mul_rpow two_pos.le (Real.sqrt_nonneg X)]
    have h2 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    have hsqrt : (Real.sqrt X) ^ (2 * m) = X ^ m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
      congr 1; ring
    rw [h2, hsqrt]
  rw [hpow] at hsum
  have hXm_le_Ym : X ^ m ≤ Y ^ m := Real.rpow_le_rpow hX_pos.le hXY hm.le
  calc ∑ χ ∈ F, ‖S χ‖ ^ (2 * m)
      ≤ (F.card : ℝ) * ((4 : ℝ) ^ m * X ^ m * (Real.log X) ^ (2 * m)) := hsum
    _ ≤ (2 * X) * ((4 : ℝ) ^ m * Y ^ m * (Real.log X) ^ (2 * m)) := by
        refine mul_le_mul hcard ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hXm_le_Ym (by positivity)) (by positivity)
    _ = (2 * (4 : ℝ) ^ m) * X * Y ^ m * (Real.log X) ^ (2 * m) := by ring


/-- Additif canonique `e_q(k) = exp(2πi k / q)` sur `ZMod q`. -/
noncomputable def stdAddChar (q : ℕ) [NeZero q] (x : ZMod q) : ℂ :=
  Complex.exp ((2 * Real.pi * (x.val : ℝ) / q : ℝ) * Complex.I)

lemma stdAddChar_zero (q : ℕ) [NeZero q] : stdAddChar q 0 = 1 := by
  simp [stdAddChar]

lemma stdAddChar_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    stdAddChar q (x + y) = stdAddChar q x * stdAddChar q y := by
  simp only [stdAddChar, ← Complex.exp_add]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  -- `(x + y).val ≡ x.val + y.val [MOD q]`, donc différence multiple de `2πi`
  have hmod : (x + y).val = (x.val + y.val) % q := ZMod.val_add x y
  have hdiv := Nat.div_add_mod (x.val + y.val) q
  set k := (x.val + y.val) / q
  have hval : ((x.val : ℝ) + (y.val : ℝ)) = (q : ℝ) * k + ((x + y).val : ℝ) := by
    rw [hmod]; exact_mod_cast hdiv.symm
  have hsum_r : ((2 * Real.pi * (x.val : ℝ) / q : ℝ) + (2 * Real.pi * (y.val : ℝ) / q : ℝ)) =
      (2 * Real.pi * ((x + y).val : ℝ) / q : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have h1 : (2 * Real.pi * (x.val : ℝ) / q : ℝ) + (2 * Real.pi * (y.val : ℝ) / q : ℝ) =
        (2 * Real.pi * ((x.val : ℝ) + (y.val : ℝ)) / q : ℝ) := by
      rw [← add_div]
      ring
    rw [h1, hval]
    field_simp
    ring
  have hexp_eq : ((2 * Real.pi * (x.val : ℝ) / q : ℝ) * Complex.I) +
      (2 * Real.pi * (y.val : ℝ) / q : ℝ) * Complex.I =
      ((2 * Real.pi * ((x + y).val : ℝ) / q : ℝ) * Complex.I) +
      (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have h2 := congr_arg (fun t : ℝ => (t : ℂ)) hsum_r
    push_cast at h2
    linear_combination Complex.I * h2
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Somme de Gauss discrète `τ(χ) := ∑_{b : ZMod q} χ(b) e_q(b)`. -/
noncomputable def gaussSum' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ b : ZMod q, χ b * stdAddChar q b
/-- **Identité de décalage de Gauss sur les unités** (`0 sorry`) :
    pour toute unité `u : (ZMod q)ˣ`,
    `star (χ u) * ∑_{a : ZMod q} star (χ a) * e_q(-a * u) = ∑_{b : ZMod q} star (χ b) * e_q(-b)`. -/
theorem gauss_shift_unit_clean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    star (χ (u : ZMod q)) * (∑ a : ZMod q, star (χ a) * stdAddChar q (-a * (u : ZMod q))) =
      ∑ b : ZMod q, star (χ b) * stdAddChar q (-b) := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Units.mulRight u) _ _ fun a => ?_
  simp only [Units.mulRight_apply]
  have hmul : star (χ ((a * (u : ZMod q)))) = star (χ a) * star (χ (u : ZMod q)) := by
    rw [map_mul, star_mul']
  rw [hmul, show -(a * (u : ZMod q)) = -a * (u : ZMod q) by ring]
  ring

/-- Contraposée du critère de conducteur : si `χ` est primitif modulo `q` et `d ∣ q` avec `d < q`,
    il existe une unité `v : (ZMod q)ˣ` telle que `v ≡ 1 (mod d)` et `χ v ≠ 1`. -/
lemma exists_unit_ker_ne_one_of_isPrimitive {q d : ℕ} [NeZero q] [NeZero d]
    (hdvd : d ∣ q) (hlt : d < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    ∃ v : (ZMod q)ˣ, ZMod.castHom hdvd (ZMod d) (v : ZMod q) = 1 ∧ χ (v : ZMod q) ≠ 1 := by
  by_contra h_all
  push_neg at h_all
  have hcond_dvd : χ.conductor ∣ d := by
    apply DirichletCharacter.conductor_dvd_of_mem_conductorSet
    rw [DirichletCharacter.mem_conductorSet_iff,
        DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd]
    intro v hv
    rw [MonoidHom.mem_ker] at hv ⊢
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one]
    apply h_all v
    have hv' := congr_arg Units.val hv
    rw [ZMod.unitsMap_val] at hv'
    simpa [ZMod.castHom_apply] using hv'
  rw [DirichletCharacter.isPrimitive_def] at hprim
  rw [hprim] at hcond_dvd
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hcond_dvd) (not_le.mpr hlt)

/-- **Annulation sur les non-unités** (`0 sorry`) :
    si `χ` est primitif modulo `q` (`q ≥ 2`) et `¬ IsUnit x`, alors
    `∑_{a : ZMod q} star (χ a) * stdAddChar q (-a * x) = 0`. -/
theorem gauss_shift_nonunit_eq_zero {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) {x : ZMod q} (hnunit : ¬ IsUnit x) :
    ∑ a : ZMod q, star (χ a) * stdAddChar q (-a * x) = 0 := by
  set g := Nat.gcd x.val q
  have hg_gt1 : 1 < g := by
    have hncop : ¬ Nat.Coprime x.val q := by
      intro hcop
      exact hnunit (by simpa [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime x.val q).mpr hcop)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.val (by omega)
    rw [Nat.coprime_iff_gcd_eq_one] at hncop
    omega
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right x.val q
  have hg_dvd_x : g ∣ x.val := Nat.gcd_dvd_left x.val q
  set d := q / g
  have hd_mul_g : d * g = q := Nat.div_mul_cancel hg_dvd_q
  have hd_dvd_q : d ∣ q := ⟨g, hd_mul_g.symm⟩
  have hd_pos : 0 < d := by
    by_contra hd0; push_neg at hd0
    have hdz : d = 0 := Nat.eq_zero_of_le_zero hd0
    rw [hdz, zero_mul] at hd_mul_g
    omega
  haveI : NeZero d := ⟨by omega⟩
  have hd_lt_q : d < q := by
    rw [← hd_mul_g]
    exact lt_mul_of_one_lt_right hd_pos hg_gt1
  obtain ⟨v, hv_mod_d, hχv_ne1⟩ := exists_unit_ker_ne_one_of_isPrimitive hd_dvd_q hd_lt_q hprim
  -- Comme `v ≡ 1 (mod d)` et `g ∣ x.val`, on a `(v - 1) * x = 0` dans `ZMod q`, soit `v * x = x` !
  have hvx_eq_x : (v : ZMod q) * x = x := by
    have hd_div_v : (d : ℤ) ∣ (((v : ZMod q).val : ℤ) - 1) := by
      have h1 : ((v : ZMod q).val : ZMod d) = 1 := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hv_mod_d
        exact hv_mod_d
      have h0 : ((((v : ZMod q).val : ℤ) - 1 : ℤ) : ZMod d) = 0 := by
        rw [Int.cast_sub, Int.cast_one, sub_eq_zero]
        exact_mod_cast h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    rcases hd_div_v with ⟨k, hk⟩
    rcases hg_dvd_x with ⟨m, hm⟩
    have hq_div : (q : ℤ) ∣ (((v : ZMod q).val : ℤ) - 1) * (x.val : ℤ) := by
      refine ⟨k * (m : ℤ), ?_⟩
      rw [hk, hm, ← hd_mul_g]
      push_cast; ring
    have hz : (((((v : ZMod q).val : ℤ) - 1) * (x.val : ℤ) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_div
    rw [Int.cast_mul, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_zero] at hz
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz
  -- Réindexation `a ↦ a * v` : `S = χ v * S` avec `χ v ≠ 1`, donc `S = 0` !
  have hχv_unit : χ (v : ZMod q) * star (χ (v : ZMod q)) = 1 := by
    have hpow : (χ (v : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow]
      exact_mod_cast (congr_arg χ (congr_arg Units.val (pow_card_eq_one (x := v))) |>.trans
        (map_one χ))
    have hn : ‖χ (v : ZMod q)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_pos.ne'
    rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  set S := ∑ a : ZMod q, star (χ a) * stdAddChar q (-a * x)
  have hS_eq : S = χ (v : ZMod q) * S := by
    simp only [S, mul_sum]
    refine Fintype.sum_equiv (Units.mulRight v) _ _ fun a => ?_
    simp only [Units.mulRight_apply]
    have hmul : star (χ (a * (v : ZMod q))) = star (χ (v : ZMod q)) * star (χ a) := by
      rw [map_mul, star_mul', mul_comm]
    have hphase : -(a * (v : ZMod q)) * x = -a * x := by
      calc -(a * (v : ZMod q)) * x = -a * ((v : ZMod q) * x) := by ring
        _ = -a * x := by rw [hvx_eq_x]
    rw [hmul, hphase]
    calc star (χ a) * stdAddChar q (-a * x)
        = (χ (v : ZMod q) * star (χ (v : ZMod q))) *
            (star (χ a) * stdAddChar q (-a * x)) := by rw [hχv_unit, one_mul]
      _ = χ (v : ZMod q) * (star (χ (v : ZMod q)) * star (χ a) * stdAddChar q (-a * x)) := by
          simp only [mul_assoc]
  have hzero : (1 - χ (v : ZMod q)) * S = 0 := by
    linear_combination hS_eq
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχv_ne1.symm)

/-- Orthogonalité discrète de `stdAddChar q` :
    `∑_{x : ZMod q} e_q(y * x) = q` si `y = 0`, et `0` sinon. -/
theorem stdAddChar_orthogonality {q : ℕ} [NeZero q] (y : ZMod q) :
    ∑ x : ZMod q, stdAddChar q (y * x) = if y = 0 then (q : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [stdAddChar_zero, ZMod.card]
  · -- Multiplication additive `x ↦ x + 1` multiplie la somme par `e_q(y) ≠ 1`
    set T := ∑ x : ZMod q, stdAddChar q (y * x)
    have hT : stdAddChar q y * T = T := by
      simp only [T, mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun x => ?_
      simp only [Equiv.coe_addRight]
      rw [mul_add, mul_one, ← stdAddChar_add, add_comm]
    have hey_ne1 : stdAddChar q y ≠ 1 := by
      intro h1
      have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (by
        intro hv0; exact hy (ZMod.val_eq_zero y |>.mp hv0))
      have hy_lt : y.val < q := ZMod.val_lt y
      have hα_pos : 0 < Real.pi * y.val / q :=
        div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hy_pos))
          (Nat.cast_pos.mpr (by omega))
      have hα_lt : Real.pi * y.val / q < Real.pi := by
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        rw [div_lt_iff₀ hq_pos]
        exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hy_lt) Real.pi_pos
      have hconj : Complex.exp (-(2 * (Real.pi * y.val / q) : ℝ) * Complex.I) = 1 := by
        have hc : star (stdAddChar q y) = 1 := by rw [h1]; simp
        rw [star_def, stdAddChar, ← Complex.exp_conj] at hc
        have hcj : (starRingEnd ℂ) ((2 * Real.pi * (y.val : ℝ) / q : ℝ) * Complex.I) =
            -(2 * Real.pi * (y.val : ℝ) / q : ℝ) * Complex.I := by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [hcj] at hc
        convert hc using 2 <;> push_cast <;> ring
      have hnorm0 : ‖(1 : ℂ) - Complex.exp (-(2 * (Real.pi * y.val / q) : ℝ) * Complex.I)‖ = 0 := by
        rw [sub_eq_zero.mpr hconj.symm, norm_zero]
      rw [norm_one_sub_exp_neg_two_mul_I hα_pos.le hα_lt.le] at hnorm0
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
      linarith
    have hz : (stdAddChar q y - 1) * T = 0 := by linear_combination hT
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hey_ne1)

/-- **Théorème de Gauss–Parseval (`0 sorry`)** :
    pour tout `q ≥ 2` et tout caractère primitif `χ : DirichletCharacter ℂ q`,
    la norme de `τ*(χ) := ∑_{b : ZMod q} star (χ b) * e_q(-b)` vaut exactement `√q`. -/
theorem norm_gaussSum_star_eq_sqrt {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    ‖∑ b : ZMod q, star (χ b) * stdAddChar q (-b)‖ = Real.sqrt q := by
  set τ := ∑ b : ZMod q, star (χ b) * stdAddChar q (-b)
  set F : ZMod q → ℂ := fun x => ∑ a : ZMod q, star (χ a) * stdAddChar q (-a * x)
  -- Calcul 1 (côté valeurs de `F x`) : `∑_x ‖F x‖^2 = φ(q) * ‖τ‖^2`
  have hway1 : (∑ x : ZMod q, (‖F x‖ ^ 2 : ℝ)) =
      (Fintype.card (ZMod q)ˣ : ℝ) * (‖τ‖ ^ 2) := by
    have hsplit : ∀ x : ZMod q, (‖F x‖ ^ 2 : ℝ) =
        if IsUnit x then ‖τ‖ ^ 2 else 0 := by
      intro x
      by_cases hu : IsUnit x
      · rw [if_pos hu]
        rcases hu with ⟨u, rfl⟩
        have hshift := gauss_shift_unit_clean χ u
        have hnorm_u : ‖χ (u : ZMod q)‖ = 1 := by
          have h1 : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
            rw [← map_pow]
            exact_mod_cast (congr_arg χ (congr_arg Units.val (pow_card_eq_one (x := u)))
              |>.trans (map_one χ))
          exact Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_pos.ne'
        have hnorm_eq : ‖F (u : ZMod q)‖ = ‖τ‖ := by
          calc ‖F (u : ZMod q)‖ = 1 * ‖F (u : ZMod q)‖ := (one_mul _).symm
            _ = ‖star (χ (u : ZMod q))‖ * ‖F (u : ZMod q)‖ := by
                rw [star_def, RCLike.norm_conj, hnorm_u]
            _ = ‖star (χ (u : ZMod q)) * F (u : ZMod q)‖ := by rw [norm_mul]
            _ = ‖τ‖ := congr_arg norm hshift
        rw [hnorm_eq]
      · rw [if_neg hu]
        have hFx : F x = 0 := gauss_shift_nonunit_eq_zero hq2 hprim hu
        rw [hFx]; simp
    simp_rw [hsplit]
    rw [sum_ite, sum_const, sum_const_zero, nsmul_eq_mul, add_zero]
    congr 1
    -- Cardinal du filtre `IsUnit` dans `ZMod q` = `Fintype.card (ZMod q)ˣ`
    norm_cast
    refine Finset.card_bij (fun (x : ZMod q) (hx : x ∈ univ.filter IsUnit) =>
        (mem_filter.mp hx).2.unit) (fun _ _ => mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have := congr_arg Units.val heq
      simpa using this
    · intro u _
      refine ⟨(u : ZMod q), mem_filter.mpr ⟨mem_univ _, u.isUnit⟩, ?_⟩
      ext; rfl
  -- Calcul 2 (Parseval additif) : `∑_x ‖F x‖^2 = q * φ(q)`
  have hway2 : ((∑ x : ZMod q, (‖F x‖ ^ 2 : ℝ)) : ℂ) =
      (q : ℂ) * (Fintype.card (ZMod q)ˣ : ℂ) := by
    have key : ((∑ x : ZMod q, (‖F x‖ ^ 2 : ℝ)) : ℂ) =
        ∑ x : ZMod q, F x * star (F x) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [key]
    show ∑ x : ZMod q, (∑ a : ZMod q, star (χ a) * stdAddChar q (-a * x)) *
        star (∑ a : ZMod q, star (χ a) * stdAddChar q (-a * x)) =
        (q : ℂ) * (Fintype.card (ZMod q)ˣ : ℂ)
    simp_rw [sum_mul, star_sum, mul_sum, star_mul', star_star]
    -- Échange : `∑x∑a∑b` → `∑a∑x∑b` (le repli `∑x∑b→∑b∑x` se fait sous `sum_congr`)
    rw [sum_comm]
    have hconj_add : ∀ y : ZMod q, star (stdAddChar q y) = stdAddChar q (-y) := fun y => by
      by_cases hy0 : y = 0
      · subst hy0; simp [stdAddChar_zero]
      · have hprod : stdAddChar q y * stdAddChar q (-y) = 1 := by
          rw [← stdAddChar_add, add_neg_cancel, stdAddChar_zero]
        have hn1 : ‖stdAddChar q y‖ = 1 := by
          simpa [stdAddChar, mul_comm] using
            Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y.val / q)
        have hconj1 : stdAddChar q y * star (stdAddChar q y) = 1 := by
          rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1]; norm_num
        exact mul_left_cancel₀ (by
          intro hz; rw [hz] at hn1; norm_num at hn1) (hconj1.trans hprod.symm)
    have dinner : ∀ a b : ZMod q,
        (∑ x : ZMod q, (star (χ a) * stdAddChar q (-a * x)) *
          (χ b * star (stdAddChar q (-b * x)))) =
        if a = b then (q : ℂ) * (star (χ a) * χ a) else 0 := by
      intro a b
      have hrew : ∀ x : ZMod q,
          (star (χ a) * stdAddChar q (-a * x)) * (χ b * star (stdAddChar q (-b * x))) =
          (star (χ a) * χ b) * stdAddChar q ((b - a) * x) := fun x => by
        rw [hconj_add (-b * x), show -(-b * x) = b * x by ring]
        have hadd : stdAddChar q (-a * x) * stdAddChar q (b * x) =
            stdAddChar q ((b - a) * x) := by
          rw [← stdAddChar_add]; congr 1; ring
        calc (star (χ a) * stdAddChar q (-a * x)) * (χ b * stdAddChar q (b * x))
            = (star (χ a) * χ b) * (stdAddChar q (-a * x) * stdAddChar q (b * x)) := by ring
          _ = (star (χ a) * χ b) * stdAddChar q ((b - a) * x) := by rw [hadd]
      simp_rw [hrew, ← mul_sum, stdAddChar_orthogonality]
      by_cases hba : b - a = 0
      · rw [if_pos hba]
        have hab : a = b := (sub_eq_zero.mp hba).symm
        subst hab
        rw [if_pos rfl]
        ring
      · rw [if_neg hba, mul_zero]
        by_cases hab : a = b
        · exfalso; exact hba (sub_eq_zero.mpr hab.symm)
        · rw [if_neg hab]
    -- Réassemblage de la diagonale `a = b`
    trans ∑ a : ZMod q, ∑ b : ZMod q, if a = b then (q : ℂ) * (star (χ a) * χ a) else 0
    · refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => dinner a b
    · simp only [sum_ite_eq, mem_univ, ite_true, ← mul_sum]
      congr 1
      -- `star (χ a) * χ a = 1` si `IsUnit a`, `0` sinon
      have hunit_ind : ∀ a : ZMod q, star (χ a) * χ a = if IsUnit a then 1 else 0 := fun a => by
        by_cases hu : IsUnit a
        · rw [if_pos hu]; rcases hu with ⟨u, rfl⟩
          have h1 : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
            rw [← map_pow]
            exact_mod_cast (congr_arg χ (congr_arg Units.val (pow_card_eq_one (x := u)))
              |>.trans (map_one χ))
          have hn1 : ‖χ (u : ZMod q)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_pos.ne'
          rw [mul_comm, star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1]; norm_num
        · rw [if_neg hu, MulChar.map_nonunit χ hu]; simp
      simp_rw [hunit_ind]
      rw [sum_ite, sum_const, sum_const_zero, nsmul_eq_mul, mul_one, add_zero]
      norm_cast
      refine Finset.card_bij (fun (x : ZMod q) (hx : x ∈ univ.filter IsUnit) =>
          (mem_filter.mp hx).2.unit) (fun _ _ => mem_univ _) ?_ ?_
      · intro x₁ _ x₂ _ heq; simpa using congr_arg Units.val heq
      · intro u _; refine ⟨(u : ZMod q), mem_filter.mpr ⟨mem_univ _, u.isUnit⟩, by ext; rfl⟩
  have hway2_r : (∑ x : ZMod q, (‖F x‖ ^ 2 : ℝ)) = (q : ℝ) * (Fintype.card (ZMod q)ˣ : ℝ) := by
    exact_mod_cast hway2
  have hphi_pos : (0 : ℝ) < Fintype.card (ZMod q)ˣ := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_eq : ‖τ‖ ^ 2 = (q : ℝ) := by nlinarith [hway1, hway2_r]
  rw [← Real.sqrt_sq (norm_nonneg τ), hsq_eq]

/-- **Théorème de Pólya–Vinogradov uniforme (`C = 2`, `0 sorry`, 100 % auto-contenu)** :
    pour tout `q ≥ 3`, tout caractère primitif `χ : DirichletCharacter ℂ q` et tout `M : ℕ`,
    `‖∑_{n < M} χ(n)‖ ≤ 2 * √q * log q`. -/
theorem polya_vinogradov_primitive {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (M : ℕ) :
    ‖∑ n ∈ range M, χ (n : ZMod q)‖ ≤ 2 * Real.sqrt q * Real.log q := by
  have hne1 : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = q := hprim
    rw [h1, DirichletCharacter.conductor_one] at hc
    omega
  rw [char_sum_range_mod χ hne1 M]
  set N := M % q
  set τ := ∑ b : ZMod q, star (χ b) * stdAddChar q (-b)
  have hτ_norm : ‖τ‖ = Real.sqrt q := norm_gaussSum_star_eq_sqrt (by omega) hprim
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  -- Identité ponctuelle pour tout `x : ZMod q` : `τ * χ x = ∑_a star (χ a) * e_q(-a * x)` ?
  -- Encore mieux : `star τ * χ x` ? Non : pour `IsUnit x`, `χ x * F x = τ` et `‖χ x‖ = 1` =>
  -- `F x = star (χ x) * τ`, donc `star (F x) = χ x * star τ` !
  have hpoint : ∀ x : ZMod q,
      star (χ x) * star τ = star (∑ a : ZMod q, star (χ a) * stdAddChar q (-a * x)) := by
    intro x
    by_cases hu : IsUnit x
    · rcases hu with ⟨u, rfl⟩
      have hshift := gauss_shift_unit_clean χ u
      -- De `star χ u * F u = τ` on tire `F u = χ u * τ`, puis `star (F u) = star χ u * star τ`
      have hn1 : χ (u : ZMod q) * star (χ (u : ZMod q)) = 1 := by
        have h1 : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
          rw [← map_pow]
          exact_mod_cast (congr_arg χ (congr_arg Units.val (pow_card_eq_one (x := u)))
            |>.trans (map_one χ))
        have hnorm1 : ‖χ (u : ZMod q)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_pos.ne'
        rw [star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
      have hFu : (∑ a : ZMod q, star (χ a) * stdAddChar q (-a * (u : ZMod q))) =
          χ (u : ZMod q) * τ := by
        have h := congr_arg ((χ (u : ZMod q)) * ·) hshift
        rwa [← mul_assoc, hn1, one_mul] at h
      rw [hFu, star_mul']
    · rw [MulChar.map_nonunit χ hu, star_zero, zero_mul,
        gauss_shift_nonunit_eq_zero (by omega) hprim hu, star_zero]
  -- Sommation sur `n < N` et échange des sommes finies :
  have hmul_sum : (∑ n ∈ range N, star (χ (n : ZMod q))) * star τ =
      star (∑ a ∈ Icc 1 (q - 1), star (χ (a : ZMod q)) *
        ∑ n ∈ range N, stdAddChar q (-(a : ZMod q) * (n : ZMod q))) := by
    rw [sum_mul]
    simp_rw [hpoint, ← star_sum]
    congr 1
    rw [sum_comm]
    -- Isoler `a = 0` (`χ 0 = 0` car `q ≥ 3 > 1`) et réindexer `ZMod q \ {0}` par `Icc 1 (q - 1)`
    haveI : Fact (1 < q) := ⟨by omega⟩
    have h0 : star (χ (0 : ZMod q)) = 0 := by simp [MulChar.map_zero]
    trans ∑ a : ZMod q, star (χ a) * ∑ n ∈ range N, stdAddChar q (-a * (n : ZMod q))
    · refine sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    · symm
      have hbij : ∑ a ∈ Icc 1 (q - 1), star (χ (a : ZMod q)) *
            ∑ n ∈ range N, stdAddChar q (-(a : ZMod q) * (n : ZMod q)) =
          ∑ z ∈ univ.erase (0 : ZMod q),
            star (χ z) * ∑ n ∈ range N, stdAddChar q (-z * (n : ZMod q)) := by
        refine sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha; rw [mem_Icc] at ha; rw [mem_erase]
          refine ⟨?_, mem_univ _⟩
          intro hz0
          have hv := congr_arg ZMod.val hz0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a < q), ZMod.val_zero] at hv
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [mem_Icc] at ha₁ ha₂
          have hv := congr_arg ZMod.val heq
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a₁ < q),
            Nat.mod_eq_of_lt (by omega : a₂ < q)] using hv
        · intro z hz; rw [mem_erase] at hz
          have hzv_pos : 0 < z.val := Nat.pos_of_ne_zero (by
            intro hv0; exact hz.1 (ZMod.val_eq_zero z |>.mp hv0))
          have hzv_lt : z.val < q := ZMod.val_lt z
          refine ⟨z.val, mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val z⟩
      rw [hbij]
      have hadd := add_sum_erase univ
        (fun z : ZMod q => star (χ z) * ∑ n ∈ range N, stdAddChar q (-z * (n : ZMod q)))
        (mem_univ 0)
      rw [h0, zero_mul, zero_add] at hadd
      exact hadd
  -- Prise de norme et conclusion via `norm_geom_sum_exp_le_inv_sin` + `sum_inv_sin_full_le` :
  have hnorm_prod : ‖∑ n ∈ range N, χ (n : ZMod q)‖ * Real.sqrt q ≤
      2 * (q : ℝ) * Real.log q := by
    have hn_lhs : ‖(∑ n ∈ range N, star (χ (n : ZMod q))) * star τ‖ =
        ‖∑ n ∈ range N, χ (n : ZMod q)‖ * Real.sqrt q := by
      rw [norm_mul, ← star_sum, star_def, RCLike.norm_conj,
        RCLike.norm_conj, hτ_norm]
    rw [← hn_lhs, hmul_sum, star_def, RCLike.norm_conj]
    calc ‖∑ a ∈ Icc 1 (q - 1), star (χ (a : ZMod q)) *
            ∑ n ∈ range N, stdAddChar q (-(a : ZMod q) * (n : ZMod q))‖
        ≤ ∑ a ∈ Icc 1 (q - 1), ‖star (χ (a : ZMod q))‖ *
            ‖∑ n ∈ range N, stdAddChar q (-(a : ZMod q) * (n : ZMod q))‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => le_of_eq (norm_mul _ _))
      _ ≤ ∑ a ∈ Icc 1 (q - 1), 1 * (Real.sin (Real.pi * a / q))⁻¹ := by
          refine sum_le_sum fun a ha => ?_
          rw [mem_Icc] at ha
          have hχ_le1 : ‖star (χ (a : ZMod q))‖ ≤ 1 := by
            rw [star_def, RCLike.norm_conj]
            by_cases hu : IsUnit (a : ZMod q)
            · rcases hu with ⟨u, heq⟩
              rw [← heq]
              have h1 : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
                rw [← map_pow]
                exact_mod_cast (congr_arg χ (congr_arg Units.val (pow_card_eq_one (x := u)))
                  |>.trans (map_one χ))
              exact le_of_eq (Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_pos.ne')
            · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
          -- Relier `stdAddChar q (-(a : ZMod q) * n)` à `exp(-2πi a n / q)` par conjugaison !
          have hgeom_eq : ‖∑ n ∈ range N, stdAddChar q (-(a : ZMod q) * (n : ZMod q))‖ =
              ‖∑ n ∈ range N, Complex.exp (-(2 * Real.pi * a * n / q : ℝ) * Complex.I)‖ := by
            have hterm : ∀ n : ℕ, stdAddChar q (-(a : ZMod q) * (n : ZMod q)) =
                Complex.exp (-(2 * Real.pi * a * n / q : ℝ) * Complex.I) := fun n => by
              -- `stdAddChar` est un morphisme additif donc `stdAddChar(-a * n) = (stdAddChar 1)^(-(a*n))`
              induction n with
              | zero => simp [stdAddChar_zero]
              | succ n ih =>
                push_cast
                rw [mul_add, mul_one, stdAddChar_add, ih]
                have hexp1 : stdAddChar q (-(a : ZMod q)) =
                    Complex.exp (-(2 * Real.pi * a / q : ℝ) * Complex.I) := by
                  have hsum0 : stdAddChar q (a : ZMod q) * stdAddChar q (-(a : ZMod q)) = 1 := by
                    rw [← stdAddChar_add, add_neg_cancel, stdAddChar_zero]
                  have hexp_pos : stdAddChar q (a : ZMod q) =
                      Complex.exp ((2 * Real.pi * a / q : ℝ) * Complex.I) := by
                    simp only [stdAddChar, ZMod.val_natCast,
                      Nat.mod_eq_of_lt (show a < q by omega)]
                  rw [hexp_pos] at hsum0
                  have hprod_exp : Complex.exp ((2 * Real.pi * a / q : ℝ) * Complex.I) *
                      Complex.exp (-(2 * Real.pi * a / q : ℝ) * Complex.I) = 1 := by
                    rw [← Complex.exp_add]; simp
                  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hsum0.trans hprod_exp.symm)
                rw [hexp1, ← Complex.exp_add]
                congr 1; push_cast; ring
            simp_rw [hterm]
          rw [hgeom_eq]
          have hgeom_bound := norm_geom_sum_exp_le_inv_sin ha.1 (by omega : a < q) N
          have hsin_pos : 0 < Real.sin (Real.pi * a / q) :=
            Real.sin_pos_of_pos_of_lt_pi
              (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr ha.1)) hq_pos) (by
              rw [div_lt_iff₀ hq_pos]
              have : (a : ℝ) < q := by exact_mod_cast (by omega : a < q)
              nlinarith [Real.pi_pos])
          exact mul_le_mul hχ_le1 hgeom_bound (norm_nonneg _) zero_le_one
      _ = ∑ a ∈ Icc 1 (q - 1), (Real.sin (Real.pi * a / q))⁻¹ := by simp
      _ ≤ 2 * (q : ℝ) * Real.log q := sum_inv_sin_full_le hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have key : ‖∑ n ∈ range N, χ (n : ZMod q)‖ * Real.sqrt q ≤
      (2 * Real.sqrt q * Real.log q) * Real.sqrt q := by
    calc ‖∑ n ∈ range N, χ (n : ZMod q)‖ * Real.sqrt q
        ≤ 2 * (q : ℝ) * Real.log q := hnorm_prod
      _ = (2 * Real.sqrt q * Real.log q) * Real.sqrt q := by
          have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
          linear_combination 2 * Real.log q * hsq.symm
  exact le_of_mul_le_mul_right key hsqrt_pos
/-- Tout caractère non principal `χ : DirichletCharacter ℂ q` a conducteur `f ≥ 3`
    (car `ZMod 1` et `ZMod 2` ont un groupe d'unités trivial). -/
theorem three_le_conductor_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    3 ≤ χ.conductor := by
  have hdvd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hpos : 0 < χ.conductor :=
    Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (NeZero.ne q))
  by_contra hlt; push_neg at hlt
  rcases DirichletCharacter.factorsThrough_conductor χ with ⟨hdf, χf, hχf⟩
  apply hne; rw [hχf]
  ext x
  -- `x : (ZMod q)ˣ` ; `((changeLevel hdf) χf) ↑x = χf (↑x).cast` et `(1) ↑x = 1`
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χf hdf x, MulChar.one_apply x.isUnit]
  rw [← ZMod.unitsMap_val hdf x]
  -- `χ.conductor ∈ {1, 2}` donc `(ZMod χ.conductor)ˣ` est trivial !
  have hf12 : χ.conductor = 1 ∨ χ.conductor = 2 := by omega
  haveI : NeZero χ.conductor := ⟨hpos.ne'⟩
  have hu1 : ZMod.unitsMap hdf x = 1 := by
    have hcard : Fintype.card (ZMod χ.conductor)ˣ = 1 := by
      rw [ZMod.card_units_eq_totient]
      rcases hf12 with h | h <;> rw [h] <;> decide
    exact (Fintype.card_le_one_iff.mp hcard.le) _ _
  rw [hu1, Units.val_one, map_one]

/-- Identité d'inversion de Möbius sur les sommes partielles imprimitives (`0 sorry`) :
    pour toute fonction `g : ℕ → ℂ` complètement multiplicative avec `g 0 = 0`, tout `r ≥ 1`
    et tout `M : ℕ`,
    `∑_{n < M, gcd n r = 1} g(n) = ∑_{d ∈ r.divisors} μ(d) * g(d) * ∑_{k < (M + d - 1) / d} ...`
    Version directe sur `Icc 1 N` (`N : ℕ`) :
    `∑_{n ∈ Icc 1 N, Coprime n r} g(n) = ∑_{d ∈ r.divisors} μ(d) * g(d) * ∑_{k ∈ Icc 1 (N / d)} g(k)`. -/
theorem moebius_sieve_sum {r : ℕ} (hr : 1 ≤ r) (g : ℕ → ℂ)
    (hmul : ∀ a b : ℕ, g (a * b) = g a * g b) (N : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => Nat.Coprime n r), g n =
      ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) * g d *
        ∑ k ∈ Icc 1 (N / d), g k := by
  haveI : NeZero r := ⟨by omega⟩
  -- `Nat.Coprime n r ↔ Nat.gcd n r = 1`, détecté par `∑_{d ∣ gcd n r} μ(d)` !
  have hdet : ∀ n : ℕ, (if Nat.Coprime n r then g n else 0) =
      ∑ d ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius d : ℂ) * g n := fun n => by
    have hg_pos : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_right n hr
    rw [← sum_mul]
    have hcast : (∑ d ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius d : ℂ)) =
        if Nat.gcd n r = 1 then 1 else 0 := by
      have hconv := congr_arg (fun F : ArithmeticFunction ℂ => F (Nat.gcd n r))
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hconv
      simp only [ArithmeticFunction.intCoe_apply] at hconv
      exact hconv
    rw [hcast]
    by_cases hg : Nat.gcd n r = 1
    · rw [if_pos hg, if_pos (Nat.coprime_iff_gcd_eq_one.mpr hg), one_mul]
    · rw [if_neg hg, if_neg (fun hc => hg (Nat.coprime_iff_gcd_eq_one.mp hc)), zero_mul]
  rw [sum_filter]
  simp_rw [hdet]
  -- Réécriture de la somme double `n ∈ Icc 1 N, d ∣ gcd n r` en `d ∣ r, n = d * k, k ∈ Icc 1 (N / d)`
  trans ∑ n ∈ Icc 1 N, ∑ d ∈ r.divisors,
      if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * g n else 0
  · refine sum_congr rfl fun n _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hr0 : r ≠ 0 := by omega
    have hg0 : Nat.gcd n r ≠ 0 := (Nat.gcd_pos_of_pos_right n hr).ne'
    tauto
  · rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hr
    rw [← sum_filter, mul_sum]
    refine sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd_pos, Nat.div_le_div_right hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [mem_filter] at hn₁ hn₂
      rw [← Nat.mul_div_cancel' hn₁.2, heq, Nat.mul_div_cancel' hn₂.2]
    · intro k hk
      rw [mem_Icc] at hk
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd_pos⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
      exact (Nat.le_div_iff_mul_le hd_pos).mp hk.2 |> fun h => by linarith [mul_comm k d]
    · intro n hn
      simp only [mem_filter] at hn
      conv_lhs => rw [← Nat.mul_div_cancel' hn.2]
      rw [hmul, mul_assoc]

end PolyVinogradov

/-! ### J.3 : `ImprimitiveLiftCore` (Hölder diviseurs + Mertens) -/
namespace ImprimitiveLiftCore

/-- **Inégalité de Hölder pondérée par Jensen (`0 sorry`, zéro exposant conjugué)** :
    soit `D : Finset ℕ` non vide d'entiers strictement positifs, `m > 1/2`,
    `γ := 1 / (2 * (2 * m - 1))`, et `G := ∑ u ∈ D, (u : ℝ) ^ (-γ)`.
    Pour toute famille `A : ℕ → ℝ` avec `0 ≤ A u`,
    `(∑ u ∈ D, A u) ^ (2 * m) ≤ G ^ (2 * m - 1) * ∑ u ∈ D, (u : ℝ) ^ (1 / 2 : ℝ) * (A u) ^ (2 * m)`. -/
theorem weighted_divisor_holder (D : Finset ℕ) (hne : D.Nonempty)
    (hpos_D : ∀ u ∈ D, 0 < u) (A : ℕ → ℝ) (hA : ∀ u ∈ D, 0 ≤ A u)
    {m : ℝ} (hm : (1 / 2 : ℝ) < m) :
    (∑ u ∈ D, A u) ^ (2 * m) ≤
      (∑ u ∈ D, (u : ℝ) ^ (-(1 / (2 * (2 * m - 1))))) ^ (2 * m - 1) *
        ∑ u ∈ D, (u : ℝ) ^ (1 / 2 : ℝ) * (A u) ^ (2 * m) := by
  set γ : ℝ := 1 / (2 * (2 * m - 1))
  set G : ℝ := ∑ u ∈ D, (u : ℝ) ^ (-γ)
  have h2m_gt1 : (1 : ℝ) < 2 * m := by linarith
  have h2m_sub_pos : (0 : ℝ) < 2 * m - 1 := by linarith
  have hG_pos : 0 < G := by
    refine sum_pos (fun u hu => ?_) hne
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hpos_D u hu)) (-γ)
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x ^ (2 * m)) :=
    convexOn_rpow h2m_gt1.le
  -- Poids normalisés `w u = (u : ℝ)^(-γ) / G` et points `x u = (u : ℝ)^γ * A u`
  have hw_nonneg : ∀ u ∈ D, 0 ≤ G⁻¹ * (u : ℝ) ^ (-γ) := fun u hu =>
    mul_nonneg (inv_nonneg.mpr hG_pos.le)
      (Real.rpow_nonneg (Nat.cast_nonneg u) _)
  have hw_sum : ∑ u ∈ D, G⁻¹ * (u : ℝ) ^ (-γ) = 1 := by
    rw [← mul_sum, inv_mul_cancel₀ hG_ne]
  have hx_mem : ∀ u ∈ D, (u : ℝ) ^ γ * A u ∈ Set.Ici (0 : ℝ) := fun u hu =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg u) _) (hA u hu)
  have hjensen := hconv.map_sum_le hw_nonneg hw_sum hx_mem
  simp only [smul_eq_mul] at hjensen
  -- Simplification du membre gauche : `∑ w_u * x_u = G⁻¹ * ∑ A u`
  have hlhs : ∑ u ∈ D, (G⁻¹ * (u : ℝ) ^ (-γ)) * ((u : ℝ) ^ γ * A u) =
      G⁻¹ * ∑ u ∈ D, A u := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (hpos_D u hu)
    have hcancel : (u : ℝ) ^ (-γ) * (u : ℝ) ^ γ = 1 := by
      rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
    calc (G⁻¹ * (u : ℝ) ^ (-γ)) * ((u : ℝ) ^ γ * A u)
        = G⁻¹ * (((u : ℝ) ^ (-γ) * (u : ℝ) ^ γ) * A u) := by ring
      _ = G⁻¹ * A u := by rw [hcancel, one_mul]
  -- Simplification du membre droit : `(u^(-γ)) * (u^γ * A u)^(2m) = u^(1/2) * (A u)^(2m)`
  have hrhs : ∑ u ∈ D, (G⁻¹ * (u : ℝ) ^ (-γ)) * (((u : ℝ) ^ γ * A u) ^ (2 * m)) =
      G⁻¹ * ∑ u ∈ D, (u : ℝ) ^ (1 / 2 : ℝ) * (A u) ^ (2 * m) := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (hpos_D u hu)
    rw [Real.mul_rpow (Real.rpow_nonneg hu_pos.le _) (hA u hu),
        ← Real.rpow_mul hu_pos.le]
    have hexp : (u : ℝ) ^ (-γ) * (u : ℝ) ^ (γ * (2 * m)) = (u : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hu_pos]
      congr 1
      have hne_sub : 2 * m - 1 ≠ 0 := ne_of_gt h2m_sub_pos
      dsimp [γ]
      field_simp [hne_sub]
      ring
    calc (G⁻¹ * (u : ℝ) ^ (-γ)) * ((u : ℝ) ^ (γ * (2 * m)) * (A u) ^ (2 * m))
        = G⁻¹ * (((u : ℝ) ^ (-γ) * (u : ℝ) ^ (γ * (2 * m))) * (A u) ^ (2 * m)) := by ring
      _ = G⁻¹ * ((u : ℝ) ^ (1 / 2 : ℝ) * (A u) ^ (2 * m)) := by rw [hexp]
  rw [hlhs, hrhs, Real.mul_rpow (inv_nonneg.mpr hG_pos.le)
      (sum_nonneg fun u hu => hA u hu),
      Real.inv_rpow hG_pos.le] at hjensen
  -- Multiplication des deux membres par `G ^ (2 * m) > 0`
  have hG2m_pos : 0 < G ^ (2 * m) := Real.rpow_pos_of_pos hG_pos (2 * m)
  have hG2m_ne : G ^ (2 * m) ≠ 0 := ne_of_gt hG2m_pos
  have hmul := mul_le_mul_of_nonneg_left hjensen hG2m_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hG2m_ne, one_mul, ← mul_assoc] at hmul
  have hG_pow : G ^ (2 * m) * G⁻¹ = G ^ (2 * m - 1) := by
    calc G ^ (2 * m) * G⁻¹ = G ^ (2 * m) * G ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = G ^ (2 * m + (-1)) := (Real.rpow_add hG_pos _ _).symm
      _ = G ^ (2 * m - 1) := by ring_nf
  rwa [hG_pow] at hmul

/-- **Borne algébrique binomiale sans calcul différentiel (`0 sorry`)** :
    pour tout `N : ℕ` et tout `t ∈ [0, 1]`, `(1 + t)^N - 1 ≤ 2^N * t`. -/
theorem one_add_pow_sub_one_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ N - 1 ≤ (2 : ℝ) ^ N * t := by
  induction N with
  | zero => simp [ht0]
  | succ n ih =>
    -- `(1 + t)^(n + 1) - 1 = (1 + t) * ((1 + t)^n - 1) + t ≤ 2 * (2^n * t) + ...` ?
    -- Encore plus fin : `(1 + t)^(n + 1) - 1 ≤ (2^(n + 1) - 1) * t ≤ 2^(n + 1) * t` !
    suffices hstrong : ∀ k : ℕ, (1 + t) ^ k - 1 ≤ ((2 : ℝ) ^ k - 1) * t by
      calc (1 + t) ^ (n + 1) - 1 ≤ ((2 : ℝ) ^ (n + 1) - 1) * t := hstrong (n + 1)
        _ ≤ (2 : ℝ) ^ (n + 1) * t := by nlinarith
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have h1t_le2 : 1 + t ≤ 2 := by linarith
      have hsub_nonneg : 0 ≤ (1 + t) ^ k - 1 := by
        have : (1 : ℝ) ≤ (1 + t) ^ k := one_le_pow₀ (by linarith)
        linarith
      calc (1 + t) ^ (k + 1) - 1
          = (1 + t) * ((1 + t) ^ k - 1) + t := by rw [pow_succ']; ring
        _ ≤ 2 * (((2 : ℝ) ^ k - 1) * t) + t := by
            have hm := mul_le_mul h1t_le2 ihk hsub_nonneg two_pos.le
            linarith
        _ = ((2 : ℝ) ^ (k + 1) - 1) * t := by rw [pow_succ']; ring


/-- Développement exact `∏_{p ∈ s} (1 + c p) = ∑_{t ∈ s.powerset} ∏_{p ∈ t} c p` (`0 sorry`). -/
lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℝ) :
    ∏ p ∈ s, (1 + c p) = ∑ t ∈ s.powerset, ∏ p ∈ t, c p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [prod_insert hqs, ih, powerset_insert, sum_union (disjoint_left.mpr fun t ht1 ht2 => by
      rw [mem_image] at ht2
      rcases ht2 with ⟨u, _, rfl⟩
      exact hqs (mem_powerset.mp ht1 (mem_insert_self q u)))]
    rw [sum_image fun u₁ _ u₂ _ heq => by
      ext x
      by_cases hxq : x = q
      · subst hxq
        exact ⟨fun hx => absurd hx (by
          intro h; exact hqs (mem_powerset.mp ‹u₁ ∈ s.powerset› h)),
          fun hx => absurd hx (by
          intro h; exact hqs (mem_powerset.mp ‹u₂ ∈ s.powerset› h))⟩
      · have := Finset.ext_iff.mp heq x
        simpa [hxq] using this]
    have hmul : ∑ u ∈ s.powerset, ∏ p ∈ insert q u, c p =
        c q * ∑ u ∈ s.powerset, ∏ p ∈ u, c p := by
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [prod_insert (fun hqu => hqs (mem_powerset.mp hu hqu))]
    rw [hmul]; ring

/-- Pour tout ensemble fini `t` de nombres premiers, `(∏ p ∈ t, p).primeFactors = t`
    et `∏ p ∈ t, p ∣ r` dès que `t ⊆ r.primeFactors` (`0 sorry`). -/
lemma primeFactors_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).primeFactors = t ∧ 0 < ∏ p ∈ t, p := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q t hqt ih =>
    have hq : q.Prime := ht q (mem_insert_self q t)
    have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (mem_insert_of_mem hp)
    rcases ih ht' with ⟨hpf, hpos⟩
    rw [prod_insert hqt]
    refine ⟨?_, Nat.mul_pos hq.pos hpos⟩
    rw [Nat.primeFactors_mul hq.ne_zero hpos.ne', hq.primeFactors, hpf, singleton_union]

lemma prod_subset_primeFactors_dvd {r : ℕ} (t : Finset ℕ) (ht : t ⊆ r.primeFactors) :
    (∏ p ∈ t, p) ∣ r := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q t hqt ih =>
    have hq_mem : q ∈ r.primeFactors := ht (mem_insert_self q t)
    have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : q ∣ r := (Nat.mem_primeFactors.mp hq_mem).2.1
    have ht_sub : t ⊆ r.primeFactors := Subset.trans (subset_insert q t) ht
    have ht_dvd : (∏ p ∈ t, p) ∣ r := ih ht_sub
    have hcop : Nat.Coprime q (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (ht_sub hp)).1
      rw [hq_prime.coprime_iff_not_dvd]
      intro hqp
      have heq : q = p := (Nat.dvd_prime hp_prime).mp hqp |>.resolve_left hq_prime.ne_one
      exact hqt (heq ▸ hp)
    rw [prod_insert hqt]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

/-- **Théorème de relèvement sans Mertens (`0 sorry`)** :
    soit `c : ℕ → ℝ` telle que `0 ≤ c p ≤ C * (p : ℝ)^(-γ)` pour tout premier `p`
    (avec `0 ≤ C` et `0 < γ`). Alors pour tout `X ≥ 3` :
    `∑_{r ∈ Icc 1 ⌊X⌋₊} r⁻¹ * (∏_{p ∈ r.primeFactors} (1 + c p)) ≤ 2 * exp(C * ∑' n : ℕ, (n : ℝ)^(-(1 + γ))) * log X`. -/
theorem mertens_free_radical_sum_le_log {c : ℕ → ℝ} {C γ X : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ) (hX : 3 ≤ X)
    (hc_nonneg : ∀ p : ℕ, p.Prime → 0 ≤ c p)
    (hc_bound : ∀ p : ℕ, p.Prime → c p ≤ C * (p : ℝ) ^ (-γ)) :
    ∑ r ∈ Icc 1 ⌊X⌋₊, (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1 + c p)) ≤
      2 * Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(1 + γ))) * Real.log X := by
  set N := ⌊X⌋₊
  have hN_ge3 : 3 ≤ N := Nat.le_floor hX
  set P_N := (Icc 1 N).filter Nat.Prime
  -- Étape 1 : chaque `r ∈ Icc 1 N` se développe sur `t ⊆ r.primeFactors ⊆ P_N`
  have hstep1 : ∑ r ∈ Icc 1 N, (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1 + c p)) ≤
      (∑ b ∈ Icc 1 N, (b : ℝ)⁻¹) * (∑ t ∈ P_N.powerset, ∏ p ∈ t, (c p / p)) := by
    simp_rw [prod_one_add_eq_sum_powerset, mul_sum]
    -- Posons `a(t) := ∏ p ∈ t, p` et `b := r / a(t)`
    have hr_bound : ∀ r ∈ Icc 1 N,
        ∑ t ∈ r.primeFactors.powerset, (r : ℝ)⁻¹ * (∏ p ∈ t, c p) =
        ∑ t ∈ P_N.powerset, if (∏ p ∈ t, p) ∣ r then
          ((r / ∏ p ∈ t, p : ℕ) : ℝ)⁻¹ * (∏ p ∈ t, (c p / p)) else 0 := by
      intro r hr
      rw [mem_Icc] at hr
      rw [← sum_filter]
      -- `t ⊆ r.primeFactors ↔ t ∈ P_N.powerset ∧ (∏ p ∈ t, p) ∣ r`
      have hset_eq : r.primeFactors.powerset =
          P_N.powerset.filter (fun t => (∏ p ∈ t, p) ∣ r) := by
        ext t
        simp only [mem_filter, mem_powerset]
        constructor
        · intro htr
          refine ⟨fun p hp => ?_, prod_subset_primeFactors_dvd t htr⟩
          have hpr := Nat.mem_primeFactors.mp (htr hp)
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.1.pos,
            (Nat.le_of_dvd hr.1 hpr.2.1).trans hr.2⟩, hpr.1⟩
        · rintro ⟨htP, hdvd⟩ p hp
          have hpP : p.Prime := (mem_filter.mp (htP hp)).2
          exact Nat.mem_primeFactors.mpr ⟨hpP,
            dvd_trans (dvd_prod_of_mem _ hp) hdvd, by omega⟩
      rw [hset_eq]
      refine sum_congr rfl fun t ht => ?_
      simp only [mem_filter, mem_powerset] at ht
      have ht_primes : ∀ p ∈ t, p.Prime := fun p hp => (mem_filter.mp (ht.1 hp)).2
      have ha_pos : 0 < ∏ p ∈ t, p := (primeFactors_prod_primes t ht_primes).2
      have hb_pos : 0 < r / ∏ p ∈ t, p := Nat.div_pos (Nat.le_of_dvd hr.1 ht.2) ha_pos
      have hprod_div : ∏ p ∈ t, (c p / p) = (∏ p ∈ t, c p) * ((∏ p ∈ t, p : ℕ) : ℝ)⁻¹ := by
        rw [prod_div_distrib, div_eq_mul_inv]; push_cast; rfl
      rw [hprod_div]
      have hr_cast : (r : ℝ) = ((∏ p ∈ t, p : ℕ) : ℝ) * ((r / ∏ p ∈ t, p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' ht.2).symm
      have hr_inv : (r : ℝ)⁻¹ = ((r / ∏ p ∈ t, p : ℕ) : ℝ)⁻¹ * ((∏ p ∈ t, p : ℕ) : ℝ)⁻¹ := by
        rw [hr_cast, mul_inv_rev]
      rw [hr_inv]; ring
    trans ∑ r ∈ Icc 1 N, ∑ t ∈ P_N.powerset,
        if (∏ p ∈ t, p) ∣ r then ((r / ∏ p ∈ t, p : ℕ) : ℝ)⁻¹ * (∏ p ∈ t, (c p / p)) else 0
    · exact le_of_eq (sum_congr rfl hr_bound)
    · rw [Finset.sum_comm]
      refine sum_le_sum fun t ht => ?_
      rw [mem_powerset] at ht
      have ht_primes : ∀ p ∈ t, p.Prime := fun p hp => (mem_filter.mp (ht hp)).2
      have ha_pos : 0 < ∏ p ∈ t, p := (primeFactors_prod_primes t ht_primes).2
      have hc_t_nonneg : 0 ≤ ∏ p ∈ t, (c p / p) :=
        prod_nonneg fun p hp => div_nonneg (hc_nonneg p (ht_primes p hp)) (Nat.cast_nonneg p)
      rw [← sum_filter, ← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hc_t_nonneg
      -- L'application `r ↦ r / a` injecte `{r ∈ Icc 1 N : a ∣ r}` dans `Icc 1 N` !
      have hbij : ∑ r ∈ (Icc 1 N).filter (fun r => (∏ p ∈ t, p) ∣ r),
            ((r / ∏ p ∈ t, p : ℕ) : ℝ)⁻¹ =
          ∑ b ∈ Icc 1 (N / ∏ p ∈ t, p), (b : ℝ)⁻¹ := by
        refine sum_bij (fun r _ => r / ∏ p ∈ t, p) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr; simp only [mem_filter, mem_Icc] at hr ⊢
          exact ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) ha_pos, Nat.div_le_div_right hr.1.2⟩
        · intro r₁ hr₁ r₂ hr₂ heq; simp only [mem_filter] at hr₁ hr₂
          rw [← Nat.mul_div_cancel' hr₁.2, heq, Nat.mul_div_cancel' hr₂.2]
        · intro b hb; rw [mem_Icc] at hb
          refine ⟨(∏ p ∈ t, p) * b, ?_, Nat.mul_div_cancel_left b ha_pos⟩
          simp only [mem_filter, mem_Icc]
          exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le ha_pos).mp hb.2 |> fun h =>
            by linarith [mul_comm b (∏ p ∈ t, p)]⟩, dvd_mul_right _ _⟩
      rw [hbij]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => inv_nonneg.mpr (Nat.cast_nonneg b))
      intro b hb; rw [mem_Icc] at hb ⊢
      exact ⟨hb.1, hb.2.trans (Nat.div_le_self N _)⟩
  -- Étape 2 : série harmonique `∑_{b=1}^N 1/b ≤ 1 + log X ≤ 2 * log X` pour `X ≥ 3`
  have hharm : ∑ b ∈ Icc 1 N, (b : ℝ)⁻¹ ≤ 2 * Real.log X := by
    have heq : (∑ b ∈ Icc 1 N, (b : ℝ)⁻¹) = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [heq]
    have h1 := harmonic_le_one_add_log N
    have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hlog_le : Real.log N ≤ Real.log X := Real.log_le_log (by positivity) hN_le_X
    have h1_le_logX : (1 : ℝ) ≤ Real.log X := by
      have hexp : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hexp
    linarith
  -- Étape 3 : `∑_{t ⊆ P_N} ∏ (c p / p) = ∏_{p ∈ P_N} (1 + c p / p) ≤ exp(C * ∑' n, n^(-(1+γ)))`
  have hexp_bound : ∑ t ∈ P_N.powerset, ∏ p ∈ t, (c p / p) ≤
      Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(1 + γ))) := by
    rw [← prod_one_add_eq_sum_powerset]
    have hle_exp : ∏ p ∈ P_N, (1 + c p / p) ≤ ∏ p ∈ P_N, Real.exp (c p / p) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
      · have hpP : p.Prime := (mem_filter.mp hp).2
        exact add_nonneg zero_le_one (div_nonneg (hc_nonneg p hpP) (Nat.cast_nonneg p))
      · simpa [add_comm] using Real.add_one_le_exp (c p / p)
    rw [← Real.exp_sum] at hle_exp
    refine hle_exp.trans (Real.exp_le_exp.mpr ?_)
    have hsum_le : ∑ p ∈ P_N, c p / p ≤ ∑ p ∈ P_N, C * (p : ℝ) ^ (-(1 + γ)) := by
      refine sum_le_sum fun p hp => ?_
      have hpP : p.Prime := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpP.pos
      calc c p / p ≤ (C * (p : ℝ) ^ (-γ)) * (p : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hc_bound p hpP) (inv_nonneg.mpr hp_pos.le)
        _ = C * ((p : ℝ) ^ (-γ) * (p : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
        _ = C * (p : ℝ) ^ (-(1 + γ)) := by
            rw [← Real.rpow_add hp_pos]; congr 1; ring
    rw [← mul_sum] at hsum_le
    refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + γ))) := by
      have := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + γ)
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using this
    exact hsumm.sum_le_tsum P_N (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- Conclusion
  have hpow_nonneg : 0 ≤ ∑ t ∈ P_N.powerset, ∏ p ∈ t, (c p / p) :=
    sum_nonneg fun t ht => prod_nonneg fun p hp =>
      div_nonneg (hc_nonneg p (mem_filter.mp (mem_powerset.mp ht hp)).2) (Nat.cast_nonneg p)
  have hharm_nonneg : 0 ≤ ∑ b ∈ Icc 1 N, (b : ℝ)⁻¹ :=
    sum_nonneg fun b _ => inv_nonneg.mpr (Nat.cast_nonneg b)
  calc ∑ r ∈ Icc 1 N, (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1 + c p))
      ≤ (∑ b ∈ Icc 1 N, (b : ℝ)⁻¹) * (∑ t ∈ P_N.powerset, ∏ p ∈ t, (c p / p)) := hstep1
    _ ≤ (2 * Real.log X) * Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(1 + γ))) :=
        mul_le_mul hharm hexp_bound hpow_nonneg (by linarith [Real.log_pos (by linarith : (1 : ℝ) < X)])
    _ = 2 * Real.exp (C * ∑' n : ℕ, (n : ℝ) ^ (-(1 + γ))) * Real.log X := by ring

end ImprimitiveLiftCore

/-! ### J.4 : `JutilaImprimitiveClosure` (`3 ≤ X/r`, `log(X/r) ≤ log X`) -/
namespace JutilaImprimitiveClosure
/-- Pour `X ≥ 3` et `r ∈ Icc 1 ⌊X / 3⌋₊`, on a `3 ≤ X / r` et `log (X / r) ≤ log X` (`0 sorry`). -/
lemma three_le_div_and_log_le {X : ℝ} {r : ℕ} (hX : 3 ≤ X)
    (hr : r ∈ Icc 1 ⌊X / 3⌋₊) :
    3 ≤ X / r ∧ Real.log (X / r) ≤ Real.log X := by
  rw [mem_Icc] at hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.1
  have hr_le : (r : ℝ) ≤ X / 3 :=
    (Nat.le_floor_iff (by linarith : 0 ≤ X / 3)).mp hr.2
  have h3_le : 3 ≤ X / r := by
    rw [le_div_iff₀ hr_pos]
    linarith
  have hdiv_le : X / r ≤ X := div_le_self (by linarith) (by exact_mod_cast hr.1)
  exact ⟨h3_le, Real.log_le_log (by linarith) hdiv_le⟩

end JutilaImprimitiveClosure

/-! ### J.5 : `JutilaClosureComplete` (interpolation Hölder rpow) -/
namespace JutilaClosureComplete

/-- Interpolation de Hölder élémentaire sur un `Finset` fini :
    pour `0 < m ≤ m₀` et `f ≥ 0`,
    `∑ χ ∈ F, (f χ)^(2m) ≤ |F|^(1 - m/m₀) * (∑ χ ∈ F, (f χ)^(2m₀))^(m/m₀)`. -/
lemma holder_interp_rpow {α : Type*} (F : Finset α) (f : α → ℝ)
    (hf : ∀ χ ∈ F, 0 ≤ f χ) {m m₀ B : ℝ}
    (hm : 0 < m) (hmm₀ : m ≤ m₀) (hB : 0 ≤ B)
    (hbound : ∑ χ ∈ F, (f χ) ^ (2 * m₀) ≤ B) :
    ∑ χ ∈ F, (f χ) ^ (2 * m) ≤ (F.card : ℝ) ^ (1 - m / m₀) * B ^ (m / m₀) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hB _)
  have hm₀ : 0 < m₀ := lt_of_lt_of_le hm hmm₀
  have hN : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hN_ne : (F.card : ℝ) ≠ 0 := ne_of_gt hN
  have hp : (1 : ℝ) ≤ m₀ / m := (one_le_div hm).mpr hmm₀
  have hp_pos : (0 : ℝ) < m₀ / m := div_pos hm₀ hm
  have hq_pos : (0 : ℝ) < m / m₀ := div_pos hm hm₀
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x ^ (m₀ / m)) :=
    convexOn_rpow hp
  have hw_nonneg : ∀ χ ∈ F, (0 : ℝ) ≤ (F.card : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr (le_of_lt hN)
  have hw_sum : ∑ _χ ∈ F, (F.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have ha_mem : ∀ χ ∈ F, (f χ) ^ (2 * m) ∈ Set.Ici (0 : ℝ) :=
    fun χ hχ => Real.rpow_nonneg (hf χ hχ) _
  have hjensen := hconv.map_sum_le hw_nonneg hw_sum ha_mem
  simp only [smul_eq_mul] at hjensen
  rw [← mul_sum, ← mul_sum] at hjensen
  have hpow : ∑ χ ∈ F, ((f χ) ^ (2 * m)) ^ (m₀ / m) = ∑ χ ∈ F, (f χ) ^ (2 * m₀) := by
    refine sum_congr rfl fun χ hχ => ?_
    rw [← Real.rpow_mul (hf χ hχ)]
    congr 1
    field_simp [ne_of_gt hm]
  rw [hpow] at hjensen
  have hstep : ((F.card : ℝ)⁻¹ * ∑ χ ∈ F, (f χ) ^ (2 * m)) ^ (m₀ / m) ≤ (F.card : ℝ)⁻¹ * B :=
    hjensen.trans (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hN)))
  have hS_nonneg : 0 ≤ (F.card : ℝ)⁻¹ * ∑ χ ∈ F, (f χ) ^ (2 * m) :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hN))
      (sum_nonneg fun χ hχ => Real.rpow_nonneg (hf χ hχ) _)
  have hinv : (m₀ / m)⁻¹ = m / m₀ := inv_div m₀ m
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_nonneg _) hstep (le_of_lt hq_pos)
  rw [← hinv, Real.rpow_rpow_inv hS_nonneg (ne_of_gt hp_pos), hinv] at hrpow
  rw [Real.mul_rpow (inv_nonneg.mpr (le_of_lt hN)) hB,
      Real.inv_rpow (le_of_lt hN)] at hrpow
  have hfinal := mul_le_mul_of_nonneg_left hrpow (le_of_lt hN)
  rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hfinal
  calc ∑ χ ∈ F, (f χ) ^ (2 * m)
      ≤ (F.card : ℝ) * (((F.card : ℝ) ^ (m / m₀))⁻¹ * B ^ (m / m₀)) := hfinal
    _ = ((F.card : ℝ) ^ (1 : ℝ) * (F.card : ℝ) ^ (-(m / m₀))) * B ^ (m / m₀) := by
        rw [Real.rpow_one, Real.rpow_neg (le_of_lt hN)]; ring
    _ = (F.card : ℝ) ^ (1 - m / m₀) * B ^ (m / m₀) := by
        rw [← Real.rpow_add hN, sub_eq_add_neg]




end JutilaClosureComplete

/-! ### J.6 : `JutilaSmallRealMoments` (cardinalite + petits m) -/
namespace JutilaSmallRealMoments
/-- **Cardinalité de `𝒮(X)` (`0 sorry`)** :
    pour tout `X ≥ 3`, `∑_{r = 1}^{⌊X⌋₊} 2 * ⌊X / r⌋₊ ≤ 4 * X * log X`. -/
theorem sum_two_mul_floor_div_le {X : ℝ} (hX : 3 ≤ X) :
    (∑ r ∈ Icc 1 ⌊X⌋₊, (2 * ⌊X / r⌋₊ : ℕ) : ℝ) ≤ 4 * X * Real.log X := by
  set N := ⌊X⌋₊
  have hX_pos : 0 < X := by linarith
  have hstep1 : (∑ r ∈ Icc 1 N, (2 * ⌊X / r⌋₊ : ℕ) : ℝ) ≤
      (2 * X) * ∑ r ∈ Icc 1 N, (r : ℝ)⁻¹ := by
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [mem_Icc] at hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.1
    have hfl : (⌊X / (r : ℝ)⌋₊ : ℝ) ≤ X / r := Nat.floor_le (div_nonneg hX_pos.le hr_pos.le)
    calc (2 : ℝ) * (⌊X / (r : ℝ)⌋₊ : ℝ) ≤ 2 * (X / r) := by linarith
      _ = (2 * X) * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
  -- Série harmonique `∑_{r=1}^N 1/r ≤ 1 + log X ≤ 2 * log X` pour `X ≥ 3`
  have hharm : ∑ r ∈ Icc 1 N, (r : ℝ)⁻¹ ≤ 2 * Real.log X := by
    have heq : (∑ r ∈ Icc 1 N, (r : ℝ)⁻¹) = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [heq]
    have h1 := harmonic_le_one_add_log N
    have hN_pos : (0 : ℝ) < N := by
      have h3N : (3 : ℕ) ≤ N := Nat.le_floor (by exact_mod_cast hX)
      exact Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log N ≤ Real.log X := Real.log_le_log hN_pos (Nat.floor_le hX_pos.le)
    have h1_le_logX : (1 : ℝ) ≤ Real.log X := by
      have hexp : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hexp
    linarith
  calc (∑ r ∈ Icc 1 N, (2 * ⌊X / r⌋₊ : ℕ) : ℝ)
      ≤ (2 * X) * ∑ r ∈ Icc 1 N, (r : ℝ)⁻¹ := hstep1
    _ ≤ (2 * X) * (2 * Real.log X) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = 4 * X * Real.log X := by ring

/-- **Moments réels bas `0 < m < 1` sur `𝒮(X)` par Hölder post-relèvement (`0 sorry`)** :
    depuis la borne imprimitive en `m₀ = 1` (`C₁ * X * Y * (log X)^C₂`) et `|S X| ≤ 4 * X * log X`,
    on obtient `∑_{χ ∈ S X} (f χ)^(2m) ≤ (4^(1-m) * C₁^m) * X * Y^m * (log X)^(1 - m + C₂ * m)`
    (en particulier pour `C₂ = 2`, exposant `1 + m > 1`, valide jusqu'au bord `Y = 1`). -/
theorem imprim_small_m_of_m_one {α : Type*} (S : ℝ → Finset α) (f : ℝ → ℝ → α → ℝ)
    {m C₁ C₂ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hC₁ : 0 < C₁)
    (hcard : ∀ X : ℝ, 3 ≤ X → ((S X).card : ℝ) ≤ 4 * X * Real.log X)
    (hholder1 : ∀ {X Y B : ℝ}, 0 ≤ B →
      ∑ χ ∈ S X, (f X Y χ) ^ (2 : ℝ) ≤ B →
      ∑ χ ∈ S X, (f X Y χ) ^ (2 * m) ≤ ((S X).card : ℝ) ^ (1 - m) * B ^ m)
    (hm_one : ∀ X Y : ℝ, 3 ≤ X → 1 ≤ Y →
      ∑ χ ∈ S X, (f X Y χ) ^ (2 : ℝ) ≤ C₁ * X * Y * (Real.log X) ^ C₂) :
    ∀ X Y : ℝ, 3 ≤ X → 1 ≤ Y →
      ∑ χ ∈ S X, (f X Y χ) ^ (2 * m) ≤
        ((4 : ℝ) ^ (1 - m) * C₁ ^ m) * X * Y ^ m * (Real.log X) ^ (1 - m + C₂ * m) := by
  intro X Y hX hY
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have h1_le_logX : (1 : ℝ) ≤ Real.log X := by
    have hexp : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hexp
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one h1_le_logX
  set B := C₁ * X * Y * (Real.log X) ^ C₂
  have hB_nonneg : 0 ≤ B := by positivity
  have hint := hholder1 hB_nonneg (hm_one X Y hX hY)
  -- Majoration du préfacteur de cardinalité `|S X|^(1 - m) ≤ 4^(1 - m) * X^(1 - m) * (log X)^(1 - m)`
  have hcard_pow : ((S X).card : ℝ) ^ (1 - m) ≤
      (4 : ℝ) ^ (1 - m) * X ^ (1 - m) * (Real.log X) ^ (1 - m) := by
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) (hcard X hX) (by linarith : 0 ≤ 1 - m)
    rw [Real.mul_rpow (by positivity) hlogX_pos.le,
        Real.mul_rpow (by norm_num) hX_pos.le] at hle
    exact hle
  -- Développement de `B ^ m`
  have hB_pow : B ^ m = C₁ ^ m * X ^ m * Y ^ m * (Real.log X) ^ (C₂ * m) := by
    dsimp [B]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogX_pos.le _),
        Real.mul_rpow (by positivity) hY_pos.le,
        Real.mul_rpow hC₁.le hX_pos.le,
        ← Real.rpow_mul hlogX_pos.le]
  -- Fusion `X^(1 - m) * X^m = X` et `(log X)^(1 - m) * (log X)^(C₂ * m) = (log X)^(1 - m + C₂ * m)`
  have hX_comb : X ^ (1 - m) * X ^ m = X := by
    rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
  have hlog_comb : (Real.log X) ^ (1 - m) * (Real.log X) ^ (C₂ * m) =
      (Real.log X) ^ (1 - m + C₂ * m) :=
    (Real.rpow_add hlogX_pos (1 - m) (C₂ * m)).symm
  calc ∑ χ ∈ S X, (f X Y χ) ^ (2 * m)
      ≤ ((S X).card : ℝ) ^ (1 - m) * B ^ m := hint
    _ ≤ ((4 : ℝ) ^ (1 - m) * X ^ (1 - m) * (Real.log X) ^ (1 - m)) * B ^ m :=
        mul_le_mul_of_nonneg_right hcard_pow (Real.rpow_nonneg hB_nonneg _)
    _ = ((4 : ℝ) ^ (1 - m) * C₁ ^ m) * (X ^ (1 - m) * X ^ m) * Y ^ m *
          ((Real.log X) ^ (1 - m) * (Real.log X) ^ (C₂ * m)) := by
        rw [hB_pow]; ring
    _ = ((4 : ℝ) ^ (1 - m) * C₁ ^ m) * X * Y ^ m * (Real.log X) ^ (1 - m + C₂ * m) := by
        rw [hX_comb, hlog_comb]

end JutilaSmallRealMoments

open KroneckerBridge PolyVinogradov

/-! ### J.7 : interfaces `JutilaPV.Basic` (`QuadraticFamily`, `momentPrim`) -/
/-- Fundamental discriminant predicate (positive or negative). -/
def IsFundamentalDiscriminant (d : ℤ) : Prop :=
  d ≠ 1 ∧
  ((Squarefree d.natAbs ∧ d % 4 = 1) ∨
   (∃ n : ℤ, d = 4 * n ∧ Squarefree n.natAbs ∧ (n % 4 = 2 ∨ n % 4 = 3)))

/-- Fundamental discriminants are nonzero (needed to put `NeZero d.natAbs`
    in context when forming the character modulo `|d|`). -/
lemma IsFundamentalDiscriminant.ne_zero {d : ℤ} (h : IsFundamentalDiscriminant d) :
    d ≠ 0 := by
  intro hd
  obtain ⟨_, ⟨hsq, _⟩ | ⟨n, hn, hsqn, _⟩⟩ := h
  · rw [hd, Int.natAbs_zero] at hsq; exact hsq.ne_zero rfl
  · rw [hd] at hn
    have h0 : n = 0 :=
      (mul_eq_zero.mp hn.symm).resolve_left (by norm_num)
    rw [h0, Int.natAbs_zero] at hsqn; exact hsqn.ne_zero rfl

/-- Kronecker quadratic character associated to a fundamental discriminant `d`,
    viewed as a primitive Dirichlet character modulo `|d|`.
    CORRIGE APRES AUDIT : `h_quad` impose desormais la primitivite - sans
    elle `gaozhao_high_moment_of_grh` s'instancierait sur des familles
    imprimitives ou l'exposant coute un log supplementaire. -/
structure QuadraticFamily (X : ℝ) where
  discriminants : Finset ℤ
  h_fund : ∀ d ∈ discriminants, IsFundamentalDiscriminant d ∧ (d.natAbs : ℝ) ≤ X
  charOf : ∀ d ∈ discriminants, ∀ [NeZero d.natAbs], DirichletCharacter ℂ d.natAbs
  h_quad : ∀ d (hd : d ∈ discriminants) [NeZero d.natAbs],
    (charOf d hd) ^ 2 = 1 ∧ charOf d hd ≠ 1 ∧ (charOf d hd).IsPrimitive

/-- Character sum of the character attached to `d`, with the `NeZero`
    instance supplied from fundamentality (d != 0). -/
noncomputable def QuadraticFamily.familyCharSum {X : ℝ} (F : QuadraticFamily X)
    (d : ℤ) (hd : d ∈ F.discriminants) (Y : ℝ) : ℂ :=
  letI : NeZero d.natAbs :=
    ⟨fun h => (F.h_fund d hd).1.ne_zero (Int.natAbs_eq_zero.mp h)⟩
  charSum (F.charOf d hd) Y

/-- Real `2m`-th moment over a finite family of quadratic characters. -/
noncomputable def momentPrim {X : ℝ} (F : QuadraticFamily X) (m : ℝ) (Y : ℝ) : ℝ :=
  ∑ d ∈ F.discriminants.attach, ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m)

/-! ### J.8 : `momentPrim_short_range` (`JutilaPV.JutilaClosure`) -/
lemma momentPrim_short_range {X Y m : ℝ} (hX : 2 ≤ X) (hY_lo : 2 ≤ Y) (hY_hi : Y ≤ 10)
    (hm : 0 < m) (F : QuadraticFamily X) (hcard : (F.discriminants.card : ℝ) ≤ 2 * X) :
    momentPrim F m Y ≤ (2 * 10 ^ m) * X * Y ^ m := by
  have hterm : ∀ d : {d // d ∈ F.discriminants},
      ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m) ≤ 10 ^ m * Y ^ m := by
    intro d
    have hnorm : ‖F.familyCharSum d.1 d.2 Y‖ ≤ Y := by
      haveI : NeZero d.1.natAbs :=
        ⟨fun h => (F.h_fund d.1 d.2).1.ne_zero (Int.natAbs_eq_zero.mp h)⟩
      unfold QuadraticFamily.familyCharSum charSum
      calc ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, F.charOf d.1 d.2 (n : ZMod d.1.natAbs)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖F.charOf d.1 d.2 (n : ZMod d.1.natAbs)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            exact DirichletCharacter.norm_le_one _ _
        _ = (⌊Y⌋₊ : ℝ) := by simp
        _ ≤ Y := Nat.floor_le (by linarith)
    have h2m : 0 ≤ 2 * m := by linarith
    have h1 : ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m) ≤ Y ^ (2 * m) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm h2m
    have h3 : Y ^ m ≤ 10 ^ m :=
      Real.rpow_le_rpow (by linarith) hY_hi (le_of_lt hm)
    calc ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m)
        ≤ Y ^ (2 * m) := h1
      _ = Y ^ m * Y ^ m := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
      _ ≤ 10 ^ m * Y ^ m :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith) m)
  unfold momentPrim
  calc ∑ d ∈ F.discriminants.attach, ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m)
      ≤ ∑ _d ∈ F.discriminants.attach, (10 ^ m * Y ^ m) :=
        Finset.sum_le_sum fun d _ => hterm d
    _ = (F.discriminants.card : ℝ) * (10 ^ m * Y ^ m) := by simp
    _ ≤ (2 * X) * (10 ^ m * Y ^ m) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        positivity
    _ = (2 * 10 ^ m) * X * Y ^ m := by ring

/-! ### J.9 : tronc capstone (`gz_mx` l.87-1374) -/

lemma charSum_subst {q₁ q₂ : ℕ} [h1 : NeZero q₁] [h2 : NeZero q₂] (hq : q₁ = q₂)
    (ψ : DirichletCharacter ℂ q₁) (χ : DirichletCharacter ℂ q₂)
    (hψχ : hq ▸ ψ = χ) (Y : ℝ) :
    charSum ψ Y = charSum χ Y := by
  subst hq
  have hinst : h1 = h2 := Subsingleton.elim h1 h2
  subst hinst
  rw [← hψχ]

lemma not_isFundamentalDiscriminant_of_natAbs_lt_three {d : ℤ} (hlt : d.natAbs < 3) :
    ¬ IsFundamentalDiscriminant d := by
  intro hd
  have hne0 : d ≠ 0 := hd.ne_zero
  have hcases : d = -2 ∨ d = -1 ∨ d = 1 ∨ d = 2 := by omega
  obtain ⟨hne1, ⟨_, hmod4⟩ | ⟨n, hdn, _, hnmod⟩⟩ := hd
  · rcases hcases with rfl | rfl | rfl | rfl <;> omega
  · rcases hcases with rfl | rfl | rfl | rfl <;> omega

lemma discriminants_eq_empty_of_lt_three {X : ℝ} (hX : X < 3) (F : QuadraticFamily X) :
    F.discriminants = ∅ := by
  ext d
  simp only [notMem_empty, iff_false]
  intro hd
  obtain ⟨hfund, hle⟩ := F.h_fund d hd
  have hlt_r : (d.natAbs : ℝ) < (3 : ℕ) := by push_cast; linarith
  exact not_isFundamentalDiscriminant_of_natAbs_lt_three (Nat.cast_lt.mp hlt_r) hfund

noncomputable def modulusCanonContrib (q : ℕ) (Y m : ℝ) : ℝ :=
  if q % 2 = 1 ∧ 2 ≤ q ∧ Squarefree q then termClass0 q Y m
  else if q % 8 = 4 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4) then termClass23 (q / 4) Y m
  else if q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8) then
    termClass4 (q / 8) Y m + termClass5 (q / 8) Y m
  else 0

lemma modulusCanonContrib_nonneg (q : ℕ) (Y m : ℝ) : 0 ≤ modulusCanonContrib q Y m := by
  unfold modulusCanonContrib
  split_ifs
  · exact termClass0_nonneg _ _ _
  · exact termClass23_nonneg _ _ _
  · exact add_nonneg (termClass4_nonneg _ _ _) (termClass5_nonneg _ _ _)
  · norm_num

lemma norm_charSum_le_modulusCanonContrib {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (hne1 : χ ≠ 1)
    (Y m : ℝ) :
    ‖charSum χ Y‖ ^ (2 * m) ≤ modulusCanonContrib q Y m := by
  have hq3 : 3 ≤ q := by
    have := PolyVinogradov.three_le_conductor_of_ne_one hne1
    rwa [(DirichletCharacter.isPrimitive_def _).mp hprim] at this
  have hq0 : q ≠ 0 := NeZero.ne q
  by_cases hodd : Odd q
  · obtain ⟨hsf, rfl⟩ := eq_jacobiDirichletChar_of_odd_primitive_quadratic hodd χ hprim hsq
    have hmod2 : q % 2 = 1 := Nat.odd_iff.mp hodd
    unfold modulusCanonContrib
    rw [if_pos ⟨hmod2, by omega, hsf⟩]
    unfold termClass0
    rw [dif_neg hq0]
  · have heven : Even q := Nat.not_odd_iff_even.mp hodd
    obtain ⟨d₀, hd0_inst, hodd_d0, hsf_d0, hcases⟩ :=
      even_primitive_quadratic_classification heven χ hprim hsq
    have hd0_ne0 : d₀ ≠ 0 := NeZero.ne d₀
    have hd0_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero hd0_ne0
    have hd0_mod2 : d₀ % 2 = 1 := Nat.odd_iff.mp hodd_d0
    rcases hcases with ⟨hq4, hχ4⟩ | ⟨hq8, hχ5⟩ | ⟨hq8, hχ6⟩
    · have h1_neg : ¬ (q % 2 = 1 ∧ 2 ≤ q ∧ Squarefree q) := by omega
      have h2_pos : q % 8 = 4 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4) := by
        have hdiv : q / 4 = d₀ := by omega
        exact ⟨by omega, by omega, by rwa [hdiv]⟩
      have hdiv : q / 4 = d₀ := by omega
      letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0_ne0⟩
      have hcs := charSum_subst hq4 (classCharF34 false d₀) χ hχ4 Y
      unfold modulusCanonContrib
      rw [if_neg h1_neg, if_pos h2_pos, hdiv]
      unfold termClass23
      rw [dif_neg hd0_ne0, hcs]
    · have h1_neg : ¬ (q % 2 = 1 ∧ 2 ≤ q ∧ Squarefree q) := by omega
      have h2_neg : ¬ (q % 8 = 4 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)) := by omega
      have hdiv : q / 8 = d₀ := by omega
      have h3_pos : q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8) := by
        refine ⟨by omega, by omega, ?_, ?_⟩ <;> rwa [hdiv]
      letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0_ne0⟩
      have hcs := charSum_subst hq8 (classCharF5 d₀) χ hχ5 Y
      unfold modulusCanonContrib
      rw [if_neg h1_neg, if_neg h2_neg, if_pos h3_pos, hdiv]
      have ht4 : termClass4 d₀ Y m = ‖charSum χ Y‖ ^ (2 * m) := by
        unfold termClass4; rw [dif_neg hd0_ne0, hcs]
      linarith [ht4, termClass5_nonneg d₀ Y m]
    · have h1_neg : ¬ (q % 2 = 1 ∧ 2 ≤ q ∧ Squarefree q) := by omega
      have h2_neg : ¬ (q % 8 = 4 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)) := by omega
      have hdiv : q / 8 = d₀ := by omega
      have h3_pos : q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8) := by
        refine ⟨by omega, by omega, ?_, ?_⟩ <;> rwa [hdiv]
      letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0_ne0⟩
      have hcs := charSum_subst hq8 (classCharF6 d₀) χ hχ6 Y
      unfold modulusCanonContrib
      rw [if_neg h1_neg, if_neg h2_neg, if_pos h3_pos, hdiv]
      have ht5 : termClass5 d₀ Y m = ‖charSum χ Y‖ ^ (2 * m) := by
        unfold termClass5; rw [dif_neg hd0_ne0, hcs]
      linarith [ht5, termClass4_nonneg d₀ Y m]

lemma sum_modulusCanonContrib_le_six_classes (X Y m : ℝ) (hX : 3 ≤ X) :
    ∑ q ∈ Icc 3 ⌊X⌋₊, modulusCanonContrib q Y m ≤
      ∑ j : Fin 6, primClassMoment j X Y m := by
  let f0 (q : ℕ) : ℝ := if q % 4 = 1 ∧ 2 ≤ q ∧ Squarefree q then termClass0 q Y m else 0
  let f1 (q : ℕ) : ℝ := if q % 4 = 3 ∧ 2 ≤ q ∧ Squarefree q then termClass0 q Y m else 0
  let f2 (q : ℕ) : ℝ := if q % 8 = 4 ∧ (q / 4) % 4 = 3 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)
    then termClass23 (q / 4) Y m else 0
  let f3 (q : ℕ) : ℝ := if q % 8 = 4 ∧ (q / 4) % 4 = 1 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)
    then termClass23 (q / 4) Y m else 0
  let f4 (q : ℕ) : ℝ := if q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8)
    then termClass4 (q / 8) Y m else 0
  let f5 (q : ℕ) : ℝ := if q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8)
    then termClass5 (q / 8) Y m else 0
  have hpoint : ∀ q ∈ Icc 3 ⌊X⌋₊,
      modulusCanonContrib q Y m ≤ f0 q + f1 q + f2 q + f3 q + f4 q + f5 q := by
    intro q _
    unfold modulusCanonContrib
    dsimp only [f0, f1, f2, f3, f4, f5]
    by_cases hodd : q % 2 = 1 ∧ 2 ≤ q ∧ Squarefree q
    · rw [if_pos hodd]
      rcases hodd with ⟨hq2, hq_ge2, hsf⟩
      have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h4 with h41 | h43
      · rw [if_pos ⟨h41, hq_ge2, hsf⟩,
            if_neg (fun h => by have := h.1; omega),
            if_neg (fun h => by have := h.1; omega),
            if_neg (fun h => by have := h.1; omega),
            if_neg (fun h => by have := h.1; omega),
            if_neg (fun h => by have := h.1; omega)]
        linarith
      · rw [if_neg (fun h => by have := h.1; omega),
            if_pos ⟨h43, hq_ge2, hsf⟩,
            if_neg (fun h => by have := h.1; omega),
            if_neg (fun h => by have := h.1; omega),
            if_neg (fun h => by have := h.1; omega),
            if_neg (fun h => by have := h.1; omega)]
        linarith
    · rw [if_neg hodd]
      have hn0 : ¬ (q % 4 = 1 ∧ 2 ≤ q ∧ Squarefree q) :=
        fun ⟨h41, h2, hsf⟩ => hodd ⟨by omega, h2, hsf⟩
      have hn1 : ¬ (q % 4 = 3 ∧ 2 ≤ q ∧ Squarefree q) :=
        fun ⟨h43, h2, hsf⟩ => hodd ⟨by omega, h2, hsf⟩
      by_cases h84 : q % 8 = 4 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)
      · rw [if_pos h84]
        rcases h84 with ⟨hq84, hq4_pos, hsf4⟩
        have hd4 : (q / 4) % 4 = 1 ∨ (q / 4) % 4 = 3 := by omega
        rcases hd4 with hm1 | hm3
        · rw [if_neg hn0, if_neg hn1,
              if_neg (fun h => by have := h.2.1; omega),
              if_pos ⟨hq84, hm1, hq4_pos, hsf4⟩,
              if_neg (fun h => by have := h.1; omega),
              if_neg (fun h => by have := h.1; omega)]
          linarith
        · rw [if_neg hn0, if_neg hn1,
              if_pos ⟨hq84, hm3, hq4_pos, hsf4⟩,
              if_neg (fun h => by have := h.2.1; omega),
              if_neg (fun h => by have := h.1; omega),
              if_neg (fun h => by have := h.1; omega)]
          linarith
      · rw [if_neg h84]
        have hn2 : ¬ (q % 8 = 4 ∧ (q / 4) % 4 = 3 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)) :=
          fun ⟨h1, _, h3, h4⟩ => h84 ⟨h1, h3, h4⟩
        have hn3 : ¬ (q % 8 = 4 ∧ (q / 4) % 4 = 1 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)) :=
          fun ⟨h1, _, h3, h4⟩ => h84 ⟨h1, h3, h4⟩
        by_cases h80 : q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8)
        · rw [if_pos h80, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_pos h80, if_pos h80]
          linarith
        · rw [if_neg h80, if_neg hn0, if_neg hn1, if_neg hn2, if_neg hn3, if_neg h80, if_neg h80]
          linarith
  have hb0 : ∑ q ∈ Icc 3 ⌊X⌋₊, f0 q ≤ primClassMoment 0 X Y m := by
    dsimp [f0]; rw [← sum_filter]
    unfold primClassMoment classSupport classTerm
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => termClass0_nonneg _ _ _)
    intro q hq; simp only [mem_filter, mem_Icc] at hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hq.1.2⟩, hq.2.1, hq.2.2.2⟩
  have hb1 : ∑ q ∈ Icc 3 ⌊X⌋₊, f1 q ≤ primClassMoment 1 X Y m := by
    dsimp [f1]; rw [← sum_filter]
    unfold primClassMoment classSupport classTerm
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => termClass0_nonneg _ _ _)
    intro q hq; simp only [mem_filter, mem_Icc] at hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hq.1.2⟩, hq.2.1, hq.2.2.2⟩
  have hb2 : ∑ q ∈ Icc 3 ⌊X⌋₊, f2 q ≤ primClassMoment 2 X Y m := by
    dsimp [f2]; rw [← sum_filter]
    unfold primClassMoment classSupport classTerm
    have hsub : (Icc 3 ⌊X⌋₊).filter
        (fun q => q % 8 = 4 ∧ (q / 4) % 4 = 3 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)) ⊆
        ((Icc 1 ⌊X / 4⌋₊).filter (fun d₀ => d₀ % 4 = 3 ∧ Squarefree d₀)).image (fun d₀ => 4 * d₀) := by
      intro q hq; simp only [mem_filter, mem_Icc] at hq
      have hd_le : q / 4 ≤ ⌊X / 4⌋₊ := by
        have e : ⌊X / 4⌋₊ = ⌊X⌋₊ / 4 := Nat.floor_div_natCast X 4
        rw [e]; exact Nat.div_le_div_right hq.1.2
      have hmul4 : 4 * (q / 4) = q := by have := hq.2.1; omega
      exact mem_image.mpr ⟨q / 4, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.2.2.2.1, hd_le⟩, hq.2.2.1, hq.2.2.2.2⟩, hmul4⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => termClass23_nonneg _ _ _)).trans ?_
    rw [sum_image (fun a _ b _ h => by omega)]
    exact le_of_eq (sum_congr rfl fun d₀ _ => by rw [Nat.mul_div_cancel_left d₀ (by decide : 0 < 4)]; simp)
  have hb3 : ∑ q ∈ Icc 3 ⌊X⌋₊, f3 q ≤ primClassMoment 3 X Y m := by
    dsimp [f3]; rw [← sum_filter]
    unfold primClassMoment classSupport classTerm
    have hsub : (Icc 3 ⌊X⌋₊).filter
        (fun q => q % 8 = 4 ∧ (q / 4) % 4 = 1 ∧ 1 ≤ q / 4 ∧ Squarefree (q / 4)) ⊆
        ((Icc 1 ⌊X / 4⌋₊).filter (fun d₀ => d₀ % 4 = 1 ∧ Squarefree d₀)).image (fun d₀ => 4 * d₀) := by
      intro q hq; simp only [mem_filter, mem_Icc] at hq
      have hd_le : q / 4 ≤ ⌊X / 4⌋₊ := by
        have e : ⌊X / 4⌋₊ = ⌊X⌋₊ / 4 := Nat.floor_div_natCast X 4
        rw [e]; exact Nat.div_le_div_right hq.1.2
      have hmul4 : 4 * (q / 4) = q := by have := hq.2.1; omega
      exact mem_image.mpr ⟨q / 4, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.2.2.2.1, hd_le⟩, hq.2.2.1, hq.2.2.2.2⟩, hmul4⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => termClass23_nonneg _ _ _)).trans ?_
    rw [sum_image (fun a _ b _ h => by omega)]
    exact le_of_eq (sum_congr rfl fun d₀ _ => by rw [Nat.mul_div_cancel_left d₀ (by decide : 0 < 4)]; simp)
  have hb4 : ∑ q ∈ Icc 3 ⌊X⌋₊, f4 q ≤ primClassMoment 4 X Y m := by
    dsimp [f4]; rw [← sum_filter]
    unfold primClassMoment classSupport classTerm
    have hsub : (Icc 3 ⌊X⌋₊).filter
        (fun q => q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8)) ⊆
        ((Icc 1 ⌊X / 8⌋₊).filter (fun d₀ => Odd d₀ ∧ Squarefree d₀)).image (fun d₀ => 8 * d₀) := by
      intro q hq; simp only [mem_filter, mem_Icc] at hq
      have hd_le : q / 8 ≤ ⌊X / 8⌋₊ := by
        have e : ⌊X / 8⌋₊ = ⌊X⌋₊ / 8 := Nat.floor_div_natCast X 8
        rw [e]; exact Nat.div_le_div_right hq.1.2
      have hmul8 : 8 * (q / 8) = q := by have := hq.2.1; omega
      exact mem_image.mpr ⟨q / 8, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.2.2.1, hd_le⟩, hq.2.2.2.1, hq.2.2.2.2⟩, hmul8⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => termClass4_nonneg _ _ _)).trans ?_
    rw [sum_image (fun a _ b _ h => by omega)]
    exact le_of_eq (sum_congr rfl fun d₀ _ => by rw [Nat.mul_div_cancel_left d₀ (by decide : 0 < 8)]; simp)
  have hb5 : ∑ q ∈ Icc 3 ⌊X⌋₊, f5 q ≤ primClassMoment 5 X Y m := by
    dsimp [f5]; rw [← sum_filter]
    unfold primClassMoment classSupport classTerm
    have hsub : (Icc 3 ⌊X⌋₊).filter
        (fun q => q % 8 = 0 ∧ 1 ≤ q / 8 ∧ Odd (q / 8) ∧ Squarefree (q / 8)) ⊆
        ((Icc 1 ⌊X / 8⌋₊).filter (fun d₀ => Odd d₀ ∧ Squarefree d₀)).image (fun d₀ => 8 * d₀) := by
      intro q hq; simp only [mem_filter, mem_Icc] at hq
      have hd_le : q / 8 ≤ ⌊X / 8⌋₊ := by
        have e : ⌊X / 8⌋₊ = ⌊X⌋₊ / 8 := Nat.floor_div_natCast X 8
        rw [e]; exact Nat.div_le_div_right hq.1.2
      have hmul8 : 8 * (q / 8) = q := by have := hq.2.1; omega
      exact mem_image.mpr ⟨q / 8, mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.2.2.1, hd_le⟩, hq.2.2.2.1, hq.2.2.2.2⟩, hmul8⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => termClass5_nonneg _ _ _)).trans ?_
    rw [sum_image (fun a _ b _ h => by omega)]
    exact le_of_eq (sum_congr rfl fun d₀ _ => by rw [Nat.mul_div_cancel_left d₀ (by decide : 0 < 8)]; simp)
  have hfin6 : ∑ j : Fin 6, primClassMoment j X Y m =
      primClassMoment 0 X Y m + primClassMoment 1 X Y m + primClassMoment 2 X Y m +
      primClassMoment 3 X Y m + primClassMoment 4 X Y m + primClassMoment 5 X Y m :=
    Fin.sum_univ_six _
  calc ∑ q ∈ Icc 3 ⌊X⌋₊, modulusCanonContrib q Y m
      ≤ ∑ q ∈ Icc 3 ⌊X⌋₊, (f0 q + f1 q + f2 q + f3 q + f4 q + f5 q) := sum_le_sum hpoint
    _ = (∑ q ∈ Icc 3 ⌊X⌋₊, f0 q) + (∑ q ∈ Icc 3 ⌊X⌋₊, f1 q) + (∑ q ∈ Icc 3 ⌊X⌋₊, f2 q) +
        (∑ q ∈ Icc 3 ⌊X⌋₊, f3 q) + (∑ q ∈ Icc 3 ⌊X⌋₊, f4 q) + (∑ q ∈ Icc 3 ⌊X⌋₊, f5 q) := by
        simp only [sum_add_distrib]
    _ ≤ primClassMoment 0 X Y m + primClassMoment 1 X Y m + primClassMoment 2 X Y m +
        primClassMoment 3 X Y m + primClassMoment 4 X Y m + primClassMoment 5 X Y m := by linarith
    _ = ∑ j : Fin 6, primClassMoment j X Y m := hfin6.symm
theorem gaozhao_high_moment_of_minimal (B : MinimalJutilaBackbone) :
    DirichletLNonvanishingRightOfHalf →
    ∀ m : ℝ, (1 + Real.sqrt 5) / 2 < m →
      ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 2 ≤ X → 10 ≤ Y → Y ≤ X →
        ∀ {X' : ℝ} (F : QuadraticFamily X'), X = X' →
          (F.discriminants.card : ℝ) ≤ 2 * X →
          momentPrim F m Y ≤ C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
  intro hGRH m hm
  choose C_cls hC_cls_pos h_cls using fun j : Fin 6 => B.gz_six_classes_mid_range hGRH j m hm
  let C_tot : ℝ := 2 * ∑ j : Fin 6, C_cls j
  have hC_tot_pos : 0 < C_tot := by
    have h0 : 0 < ∑ j : Fin 6, C_cls j := sum_pos (fun j _ => hC_cls_pos j) univ_nonempty
    dsimp [C_tot]; linarith
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro X Y _hX2 hY10 hYX X' F hXX _hcard
  subst hXX
  have hX3 : 3 ≤ X := by linarith
  have hmaps : ∀ d ∈ F.discriminants.attach, d.1.natAbs ∈ Icc 3 ⌊X⌋₊ := by
    intro d _
    obtain ⟨hfund, hle⟩ := F.h_fund d.1 d.2
    have hge3 : 3 ≤ d.1.natAbs := by
      by_contra hlt; push_neg at hlt
      exact not_isFundamentalDiscriminant_of_natAbs_lt_three hlt hfund
    exact mem_Icc.mpr ⟨hge3, Nat.le_floor hle⟩
  unfold momentPrim
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ q ∈ Icc 3 ⌊X⌋₊,
      ∑ d ∈ F.discriminants.attach.filter (fun d => d.1.natAbs = q),
        ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m) ≤
      2 * modulusCanonContrib q Y m := by
    intro q _
    have heach : ∀ d ∈ F.discriminants.attach.filter (fun d => d.1.natAbs = q),
        ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m) ≤ modulusCanonContrib q Y m := by
      intro d hd
      rw [mem_filter] at hd
      letI : NeZero d.1.natAbs := ⟨fun h => (F.h_fund d.1 d.2).1.ne_zero (Int.natAbs_eq_zero.mp h)⟩
      obtain ⟨hsq, hne1, hprim⟩ := F.h_quad d.1 d.2
      have hle := norm_charSum_le_modulusCanonContrib (F.charOf d.1 d.2) hprim hsq hne1 Y m
      have hdq : d.1.natAbs = q := hd.2
      exact hle.trans (le_of_eq (congrArg (fun n => modulusCanonContrib n Y m) hdq))
    have hcard2 : ((F.discriminants.attach.filter (fun d => d.1.natAbs = q)).card : ℝ) ≤ 2 := by
      have hinj : (F.discriminants.attach.filter (fun d => d.1.natAbs = q)).card ≤
          ({(q : ℤ), -(q : ℤ)} : Finset ℤ).card := by
        refine card_le_card_of_injOn (fun d => d.1) ?_ (fun d₁ _ d₂ _ h => Subtype.ext h)
        intro d hd
        rw [mem_coe, mem_filter] at hd
        simp only [mem_coe, mem_insert, mem_singleton]
        rcases Int.natAbs_eq d.1 with h | h
        · left; rw [← hd.2]; exact h
        · right; rw [← hd.2]; exact h
      exact_mod_cast hinj.trans (card_insert_le _ _)
    calc ∑ d ∈ F.discriminants.attach.filter (fun d => d.1.natAbs = q),
          ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m)
        ≤ ((F.discriminants.attach.filter (fun d => d.1.natAbs = q)).card : ℝ) *
            modulusCanonContrib q Y m :=
          (sum_le_sum heach).trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ 2 * modulusCanonContrib q Y m :=
          mul_le_mul_of_nonneg_right hcard2 (modulusCanonContrib_nonneg q Y m)
  calc ∑ q ∈ Icc 3 ⌊X⌋₊, ∑ d ∈ F.discriminants.attach.filter (fun d => d.1.natAbs = q),
          ‖F.familyCharSum d.1 d.2 Y‖ ^ (2 * m)
      ≤ 2 * ∑ q ∈ Icc 3 ⌊X⌋₊, modulusCanonContrib q Y m :=
        (sum_le_sum hfiber).trans (by rw [← mul_sum])
    _ ≤ 2 * ∑ j : Fin 6, primClassMoment j X Y m :=
        mul_le_mul_of_nonneg_left (sum_modulusCanonContrib_le_six_classes X Y m hX3) two_pos.le
    _ ≤ 2 * ∑ j : Fin 6, (C_cls j * (X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) two_pos.le
        simpa [mul_assoc] using h_cls j X Y hX3 hY10 hYX
    _ = C_tot * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
        rw [← sum_mul]; dsimp [C_tot]; ring

/-! ### 3. Clôture primitive sans `armon_long_range` (via `PolyVinogradov` `C = 2` et `HolderInterp`) -/

lemma norm_charSum_le_pv {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (Y : ℝ) :
    ‖charSum χ Y‖ ≤ 2 * Real.sqrt q * Real.log q := by
  haveI : Fact (1 < q) := ⟨by omega⟩
  have h0 : χ (0 : ZMod q) = 0 := MulChar.map_zero χ
  have hrange : ∀ N : ℕ, ∑ n ∈ Icc 1 N, χ (n : ZMod q) = ∑ n ∈ range (N + 1), χ (n : ZMod q) := by
    intro N
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      have hins : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp), sum_range_succ, ih, add_comm]
  unfold charSum
  rw [hrange ⌊Y⌋₊]
  exact polya_vinogradov_primitive hq hprim (⌊Y⌋₊ + 1)

lemma one_le_log_of_three_le {X : ℝ} (hX : 3 ≤ X) : (1 : ℝ) ≤ Real.log X := by
  have hexp : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hexp

theorem jutila_prim_all_ranges_minimal (B : MinimalJutilaBackbone) (m : ℝ)
    (hm : (1 + Real.sqrt 5) / 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ {X' : ℝ} (F : QuadraticFamily X'), X = X' →
        (F.discriminants.card : ℝ) ≤ 2 * X →
        momentPrim F m Y ≤ C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
  have hm_pos : 0 < m := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hm_gt1 : 1 < m := by
    have : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hexp_ge_2m : 2 * m ≤ 2 * m ^ 2 - m + 1 := by nlinarith
  obtain ⟨C_mid, hC_mid_pos, h_mid⟩ := gaozhao_high_moment_of_minimal B grh_dirichlet m hm
  let C_pv : ℝ := 2 * (4 : ℝ) ^ m
  let C : ℝ := max C_mid (max C_pv (2 * (10 : ℝ) ^ m))
  refine ⟨C, lt_of_lt_of_le hC_mid_pos (le_max_left _ _), ?_⟩
  intro X Y hX hY X' F hXX hcard
  subst hXX
  by_cases hX3 : X < 3
  · have hemp := discriminants_eq_empty_of_lt_three hX3 F
    have h0 : momentPrim F m Y = 0 := by
      unfold momentPrim; rw [Finset.attach_eq_empty_iff.mpr hemp, sum_empty]
    rw [h0]
    have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hC_pos : 0 < C := lt_of_lt_of_le hC_mid_pos (le_max_left _ _)
    positivity
  · push_neg at hX3
    have h1_le_logX := one_le_log_of_three_le hX3
    have hXY_nn : 0 ≤ X * Y ^ m := by positivity
    by_cases hYX : X ≤ Y
    · have hpv_each : ∀ d ∈ F.discriminants.attach,
          ‖F.familyCharSum d.1 d.2 Y‖ ≤ 2 * Real.sqrt X * Real.log X := by
        intro d _
        obtain ⟨hfund, hle⟩ := F.h_fund d.1 d.2
        letI : NeZero d.1.natAbs := ⟨fun h => hfund.ne_zero (Int.natAbs_eq_zero.mp h)⟩
        obtain ⟨_, hne1, hprim⟩ := F.h_quad d.1 d.2
        have hq3 : 3 ≤ d.1.natAbs := by
          have := PolyVinogradov.three_le_conductor_of_ne_one hne1
          rwa [(DirichletCharacter.isPrimitive_def _).mp hprim] at this
        have h1 := norm_charSum_le_pv hq3 hprim Y
        show ‖charSum (F.charOf d.1 d.2) Y‖ ≤ 2 * Real.sqrt X * Real.log X
        have hsq_le : Real.sqrt d.1.natAbs ≤ Real.sqrt X := Real.sqrt_le_sqrt hle
        have hlog_le : Real.log d.1.natAbs ≤ Real.log X :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle
        have hlog_q_nn : 0 ≤ Real.log d.1.natAbs :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d.1.natAbs))
        have hm1 := mul_le_mul hsq_le hlog_le hlog_q_nn (Real.sqrt_nonneg X)
        linarith
      have hcard_att : (F.discriminants.attach.card : ℝ) ≤ 2 * X := by simpa using hcard
      have hpv_mom := jutila_prim_large_Y_of_pv F.discriminants.attach
        (fun d => F.familyCharSum d.1 d.2 Y) hX3 hYX hm_pos hcard_att hpv_each
      have hlog_mono : (Real.log X) ^ (2 * m) ≤ (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_logX hexp_ge_2m
      have hC_le : C_pv ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have hC_pos : 0 < C := lt_of_lt_of_le hC_mid_pos (le_max_left _ _)
      calc momentPrim F m Y
          ≤ (C_pv * (X * Y ^ m)) * (Real.log X) ^ (2 * m) := by
              unfold momentPrim; dsimp [C_pv] at *; linarith
        _ ≤ (C * (X * Y ^ m)) * (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC_le hXY_nn) hlog_mono
              (by positivity) (by positivity)
        _ = C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by ring
    · push_neg at hYX
      by_cases hY10 : Y ≤ 10
      · have h1 := momentPrim_short_range hX hY hY10 hm_pos F hcard
        have h1_le_pow : (1 : ℝ) ≤ (Real.log X) ^ (2 * m ^ 2 - m + 1) := by
          simpa using Real.rpow_le_rpow_of_exponent_le h1_le_logX (by nlinarith : (0 : ℝ) ≤ 2 * m ^ 2 - m + 1)
        have hC_le : 2 * (10 : ℝ) ^ m ≤ C := (le_max_right _ _).trans (le_max_right _ _)
        have hC_pos : 0 < C := lt_of_lt_of_le hC_mid_pos (le_max_left _ _)
        calc momentPrim F m Y
            ≤ (2 * (10 : ℝ) ^ m * (X * Y ^ m)) * 1 := by linarith
          _ ≤ (C * (X * Y ^ m)) * (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC_le hXY_nn) h1_le_pow zero_le_one (by positivity)
          _ = C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by ring
      · push_neg at hY10
        have h1 := h_mid X Y hX hY10.le hYX.le F rfl hcard
        have hC_le : C_mid ≤ C := le_max_left _ _
        calc momentPrim F m Y
            ≤ (C_mid * (X * Y ^ m)) * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by linarith
          _ ≤ (C * (X * Y ^ m)) * (Real.log X) ^ (2 * m ^ 2 - m + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hXY_nn) (by positivity)
          _ = C * X * Y ^ m * (Real.log X) ^ (2 * m ^ 2 - m + 1) := by ring

theorem jutila_prim_all_real_m_minimal (B : MinimalJutilaBackbone) (m : ℝ) (hm : 0 < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (F : QuadraticFamily X), (F.discriminants.card : ℝ) ≤ 2 * X →
        momentPrim F m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂ := by
  by_cases hm_gold : (1 + Real.sqrt 5) / 2 < m
  · obtain ⟨C, hC, h⟩ := jutila_prim_all_ranges_minimal B m hm_gold
    exact ⟨C, 2 * m ^ 2 - m + 1, hC, by nlinarith, fun X Y hX hY F hc => h X Y hX hY F rfl hc⟩
  · have hs5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hm_le2 : m ≤ 2 := by linarith
    have h2_gold : (1 + Real.sqrt 5) / 2 < (2 : ℝ) := by linarith
    obtain ⟨C₂, hC₂, h2⟩ := jutila_prim_all_ranges_minimal B 2 h2_gold
    have hpow2 : (2 : ℝ) * 2 ^ 2 - 2 + 1 = 7 := by norm_num
    refine ⟨(2 : ℝ) ^ (1 - m / 2) * C₂ ^ (m / 2), 7 * (m / 2), by positivity, by positivity, ?_⟩
    intro X Y hX hY F hcard
    have hX_pos : 0 < X := by linarith
    have hY_pos : 0 < Y := by linarith
    have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
    set B_val := C₂ * X * Y ^ (2 : ℝ) * (Real.log X) ^ (7 : ℝ)
    have h2_bound : momentPrim F 2 Y ≤ B_val := by
      have := h2 X Y hX hY F rfl hcard
      rwa [hpow2] at this
    have hint := JutilaClosureComplete.holder_interp_rpow F.discriminants.attach
      (fun d => ‖F.familyCharSum d.1 d.2 Y‖) (fun _ _ => norm_nonneg _)
      hm hm_le2 (by positivity : 0 ≤ B_val) h2_bound
    have hcard_att : (F.discriminants.attach.card : ℝ) ^ (1 - m / 2) ≤ (2 * X) ^ (1 - m / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by simpa using hcard) (by linarith)
    have h2X_pow : (2 * X) ^ (1 - m / 2) = (2 : ℝ) ^ (1 - m / 2) * X ^ (1 - m / 2) :=
      Real.mul_rpow two_pos.le hX_pos.le
    have hB_pow : B_val ^ (m / 2) =
        C₂ ^ (m / 2) * X ^ (m / 2) * Y ^ m * (Real.log X) ^ (7 * (m / 2)) := by
      dsimp [B_val]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_pos.le _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hY_pos.le _),
          Real.mul_rpow hC₂.le hX_pos.le,
          ← Real.rpow_mul hY_pos.le, ← Real.rpow_mul hlog_pos.le]
      have : (2 : ℝ) * (m / 2) = m := by ring
      rw [this]
    have hX_comb : X ^ (1 - m / 2) * X ^ (m / 2) = X := by
      rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
    calc momentPrim F m Y
        ≤ (F.discriminants.attach.card : ℝ) ^ (1 - m / 2) * B_val ^ (m / 2) := hint
      _ ≤ (2 * X) ^ (1 - m / 2) * B_val ^ (m / 2) :=
          mul_le_mul_of_nonneg_right hcard_att (by positivity)
      _ = ((2 : ℝ) ^ (1 - m / 2) * C₂ ^ (m / 2)) *
            (X ^ (1 - m / 2) * X ^ (m / 2)) * Y ^ m * (Real.log X) ^ (7 * (m / 2)) := by
          rw [h2X_pow, hB_pow]; ring
      _ = (2 : ℝ) ^ (1 - m / 2) * C₂ ^ (m / 2) * X * Y ^ m * (Real.log X) ^ (7 * (m / 2)) := by
          rw [hX_comb]

/-! ### 4. Section 4 directe (`0 sorry`, sans `QuadraticFamily` auxiliaire) : clôture sur `S(X)` -/

lemma classTerm_bounds (j : Fin 6) {X Y : ℝ} (hX : 3 ≤ X) (hY1 : 1 ≤ Y) :
    ∃ g : ℕ → ℝ, (∀ d₀ ∈ classSupport j X, 0 ≤ g d₀ ∧
      (∀ μ : ℝ, classTerm j d₀ Y μ = (g d₀) ^ (2 * μ)) ∧
      g d₀ ≤ Y ∧ g d₀ ≤ 2 * Real.sqrt X * Real.log X) := by
  have hp_d0_all : ∀ {d₀ : ℕ} [NeZero d₀], Odd d₀ → Squarefree d₀ →
      (jacobiDirichletChar d₀).IsPrimitive := fun {d₀} _ ho hsf => by
    rcases eq_or_ne d₀ 1 with rfl | hne1
    · rw [DirichletCharacter.isPrimitive_def]
      exact Nat.dvd_one.mp (DirichletCharacter.conductor_dvd_level _)
    · have : 1 < d₀ := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne d₀, hne1⟩
      exact jacobiDirichletChar_isPrimitive this ho hsf
  have htriv_cs : ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ‖charSum ψ Y‖ ≤ Y := fun ψ => by
    unfold charSum
    calc ‖∑ n ∈ Icc 1 ⌊Y⌋₊, ψ (n : ZMod _)‖
        ≤ ∑ _n ∈ Icc 1 ⌊Y⌋₊, (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun n _ => DirichletCharacter.norm_le_one _ _)
      _ = (⌊Y⌋₊ : ℝ) := by simp
      _ ≤ Y := Nat.floor_le (by linarith)
  have hpv_mono : ∀ {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q},
      3 ≤ q → (q : ℝ) ≤ X → ψ.IsPrimitive → ‖charSum ψ Y‖ ≤ 2 * Real.sqrt X * Real.log X := by
    intro q _ ψ hq3 hqX hprim
    have h1 := norm_charSum_le_pv hq3 hprim Y
    have hs := Real.sqrt_le_sqrt hqX
    have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hqX
    have hlnn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm := mul_le_mul hs hl hlnn (Real.sqrt_nonneg X)
    linarith
  fin_cases j
  · refine ⟨fun d₀ => if hd0 : d₀ = 0 then 0 else
      letI : NeZero d₀ := ⟨hd0⟩; ‖charSum (jacobiDirichletChar d₀) Y‖, fun d₀ hd₀ => ?_⟩
    unfold classSupport at hd₀; dsimp only at hd₀; simp only [mem_filter, mem_Icc] at hd₀
    have hd0_ne : d₀ ≠ 0 := by omega
    letI : NeZero d₀ := ⟨hd0_ne⟩
    have hprim := jacobiDirichletChar_isPrimitive (by omega) (Nat.odd_iff.mpr (by omega)) hd₀.2.2
    have hqX : (d₀ : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hd₀.1.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [dif_neg hd0_ne]; exact norm_nonneg _
    · intro μ; show termClass0 d₀ Y μ = _; unfold termClass0; simp only [dif_neg hd0_ne]
    · dsimp only; rw [dif_neg hd0_ne]; exact htriv_cs _
    · dsimp only; rw [dif_neg hd0_ne]; exact hpv_mono (by omega) hqX hprim
  · refine ⟨fun d₀ => if hd0 : d₀ = 0 then 0 else
      letI : NeZero d₀ := ⟨hd0⟩; ‖charSum (jacobiDirichletChar d₀) Y‖, fun d₀ hd₀ => ?_⟩
    unfold classSupport at hd₀; dsimp only at hd₀; simp only [mem_filter, mem_Icc] at hd₀
    have hd0_ne : d₀ ≠ 0 := by omega
    letI : NeZero d₀ := ⟨hd0_ne⟩
    have hprim := jacobiDirichletChar_isPrimitive (by omega) (Nat.odd_iff.mpr (by omega)) hd₀.2.2
    have hqX : (d₀ : ℝ) ≤ X := (Nat.le_floor_iff (by linarith)).mp hd₀.1.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [dif_neg hd0_ne]; exact norm_nonneg _
    · intro μ; show termClass0 d₀ Y μ = _; unfold termClass0; simp only [dif_neg hd0_ne]
    · dsimp only; rw [dif_neg hd0_ne]; exact htriv_cs _
    · dsimp only; rw [dif_neg hd0_ne]; exact hpv_mono (by omega) hqX hprim
  · refine ⟨fun d₀ => if hd0 : d₀ = 0 then 0 else
      letI : NeZero d₀ := ⟨hd0⟩; letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      ‖charSum (classCharF34 false d₀) Y‖, fun d₀ hd₀ => ?_⟩
    unfold classSupport at hd₀; dsimp only at hd₀; simp only [mem_filter, mem_Icc] at hd₀
    have hd0_ne : d₀ ≠ 0 := by omega
    letI : NeZero d₀ := ⟨hd0_ne⟩
    letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0_ne⟩
    have ho : Odd d₀ := Nat.odd_iff.mpr (by omega)
    have hcop : Nat.Coprime 4 d₀ := by
      rcases ho with ⟨k, rfl⟩; exact (Nat.coprime_two_left.mpr (odd_two_mul_add_one k)).pow_left 2
    have hprim := mul_changeLevel_isPrimitive_of_coprime hcop chiNegFour_isPrimitive (hp_d0_all ho hd₀.2.2)
    have hqX : ((4 * d₀ : ℕ) : ℝ) ≤ X := by
      have := (Nat.le_floor_iff (by linarith)).mp hd₀.1.2; push_cast; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [dif_neg hd0_ne]; exact norm_nonneg _
    · intro μ; show termClass23 d₀ Y μ = _; unfold termClass23; simp only [dif_neg hd0_ne]
    · dsimp only; rw [dif_neg hd0_ne]; exact htriv_cs _
    · dsimp only; rw [dif_neg hd0_ne]; exact hpv_mono (by omega) hqX hprim
  · refine ⟨fun d₀ => if hd0 : d₀ = 0 then 0 else
      letI : NeZero d₀ := ⟨hd0⟩; letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      ‖charSum (classCharF34 false d₀) Y‖, fun d₀ hd₀ => ?_⟩
    unfold classSupport at hd₀; dsimp only at hd₀; simp only [mem_filter, mem_Icc] at hd₀
    have hd0_ne : d₀ ≠ 0 := by omega
    letI : NeZero d₀ := ⟨hd0_ne⟩
    letI : NeZero (4 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0_ne⟩
    have ho : Odd d₀ := Nat.odd_iff.mpr (by omega)
    have hcop : Nat.Coprime 4 d₀ := by
      rcases ho with ⟨k, rfl⟩; exact (Nat.coprime_two_left.mpr (odd_two_mul_add_one k)).pow_left 2
    have hprim := mul_changeLevel_isPrimitive_of_coprime hcop chiNegFour_isPrimitive (hp_d0_all ho hd₀.2.2)
    have hqX : ((4 * d₀ : ℕ) : ℝ) ≤ X := by
      have := (Nat.le_floor_iff (by linarith)).mp hd₀.1.2; push_cast; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [dif_neg hd0_ne]; exact norm_nonneg _
    · intro μ; show termClass23 d₀ Y μ = _; unfold termClass23; simp only [dif_neg hd0_ne]
    · dsimp only; rw [dif_neg hd0_ne]; exact htriv_cs _
    · dsimp only; rw [dif_neg hd0_ne]; exact hpv_mono (by omega) hqX hprim
  · refine ⟨fun d₀ => if hd0 : d₀ = 0 then 0 else
      letI : NeZero d₀ := ⟨hd0⟩; letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      ‖charSum (classCharF5 d₀) Y‖, fun d₀ hd₀ => ?_⟩
    unfold classSupport at hd₀; dsimp only at hd₀; simp only [mem_filter, mem_Icc] at hd₀
    have hd0_ne : d₀ ≠ 0 := by omega
    letI : NeZero d₀ := ⟨hd0_ne⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0_ne⟩
    have hcop : Nat.Coprime 8 d₀ := by
      rcases hd₀.2.1 with ⟨k, rfl⟩; exact (Nat.coprime_two_left.mpr (odd_two_mul_add_one k)).pow_left 3
    have hprim := mul_changeLevel_isPrimitive_of_coprime hcop chiEight_isPrimitive (hp_d0_all hd₀.2.1 hd₀.2.2)
    have hqX : ((8 * d₀ : ℕ) : ℝ) ≤ X := by
      have := (Nat.le_floor_iff (by linarith)).mp hd₀.1.2; push_cast; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [dif_neg hd0_ne]; exact norm_nonneg _
    · intro μ; show termClass4 d₀ Y μ = _; unfold termClass4; simp only [dif_neg hd0_ne]
    · dsimp only; rw [dif_neg hd0_ne]; exact htriv_cs _
    · dsimp only; rw [dif_neg hd0_ne]; exact hpv_mono (by omega) hqX hprim
  · refine ⟨fun d₀ => if hd0 : d₀ = 0 then 0 else
      letI : NeZero d₀ := ⟨hd0⟩; letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0⟩
      ‖charSum (classCharF6 d₀) Y‖, fun d₀ hd₀ => ?_⟩
    unfold classSupport at hd₀; dsimp only at hd₀; simp only [mem_filter, mem_Icc] at hd₀
    have hd0_ne : d₀ ≠ 0 := by omega
    letI : NeZero d₀ := ⟨hd0_ne⟩
    letI : NeZero (8 * d₀) := ⟨Nat.mul_ne_zero (by decide) hd0_ne⟩
    have hcop : Nat.Coprime 8 d₀ := by
      rcases hd₀.2.1 with ⟨k, rfl⟩; exact (Nat.coprime_two_left.mpr (odd_two_mul_add_one k)).pow_left 3
    have hprim := mul_changeLevel_isPrimitive_of_coprime hcop chiNegEight_isPrimitive (hp_d0_all hd₀.2.1 hd₀.2.2)
    have hqX : ((8 * d₀ : ℕ) : ℝ) ≤ X := by
      have := (Nat.le_floor_iff (by linarith)).mp hd₀.1.2; push_cast; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [dif_neg hd0_ne]; exact norm_nonneg _
    · intro μ; show termClass5 d₀ Y μ = _; unfold termClass5; simp only [dif_neg hd0_ne]
    · dsimp only; rw [dif_neg hd0_ne]; exact htriv_cs _
    · dsimp only; rw [dif_neg hd0_ne]; exact hpv_mono (by omega) hqX hprim
/-- **Borne directe sur `primClassMoment j X' Y' m` pour tous `X' ≥ 3, Y' ≥ 1, m > 0` (`0 sorry`)** -/
lemma primClassMoment_all_Y_all_m (B : MinimalJutilaBackbone) (j : Fin 6) (m : ℝ) (hm : 0 < m) :
    ∃ C_j c₂_j : ℝ, 0 < C_j ∧ 0 < c₂_j ∧ ∀ (X' Y' : ℝ), 3 ≤ X' → 1 ≤ Y' →
      primClassMoment j X' Y' m ≤ C_j * X' * Y' ^ m * (Real.log X') ^ c₂_j := by
  have hlarge : ∀ μ : ℝ, (1 + Real.sqrt 5) / 2 < μ →
      ∃ C : ℝ, 0 < C ∧ ∀ (X' Y' : ℝ), 3 ≤ X' → 1 ≤ Y' →
        primClassMoment j X' Y' μ ≤ C * X' * Y' ^ μ * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) := by
    intro μ hμ
    have hμ_pos : 0 < μ := by have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); linarith
    have hμ_gt1 : 1 < μ := by have : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
                              linarith
    have hexp : 2 * μ ≤ 2 * μ ^ 2 - μ + 1 := by nlinarith
    obtain ⟨C_mid, hC_mid, hmid⟩ := B.gz_six_classes_mid_range grh_dirichlet j μ hμ
    let C : ℝ := max C_mid (max (2 * (4 : ℝ) ^ μ) ((10 : ℝ) ^ (2 * μ)))
    have hC_pos : 0 < C := lt_of_lt_of_le hC_mid (le_max_left _ _)
    refine ⟨C, hC_pos, fun X' Y' hX' hY' => ?_⟩
    obtain ⟨g, hg⟩ := classTerm_bounds j hX' hY'
    have h1_log := one_le_log_of_three_le hX'
    have hXY_nn : 0 ≤ X' * Y' ^ μ := by positivity
    have hcard := classSupport_card_le_edge j hX'
    by_cases hY10 : Y' < 10
    · have hsum : primClassMoment j X' Y' μ ≤ (10 : ℝ) ^ (2 * μ) * X' * Y' ^ μ := by
        unfold primClassMoment
        have hle10 : ∀ d₀ ∈ classSupport j X', classTerm j d₀ Y' μ ≤ (10 : ℝ) ^ (2 * μ) := fun d₀ hd₀ => by
          rw [(hg d₀ hd₀).2.1 μ]
          exact Real.rpow_le_rpow (hg d₀ hd₀).1 ((hg d₀ hd₀).2.2.1.trans hY10.le) (by positivity)
        have h1Y : (1 : ℝ) ≤ Y' ^ μ := Real.one_le_rpow hY' hμ_pos.le
        calc ∑ d₀ ∈ classSupport j X', classTerm j d₀ Y' μ
            ≤ ((classSupport j X').card : ℝ) * (10 : ℝ) ^ (2 * μ) :=
              (sum_le_sum hle10).trans (by rw [sum_const, nsmul_eq_mul])
          _ ≤ X' * ((10 : ℝ) ^ (2 * μ) * Y' ^ μ) := by
              refine mul_le_mul hcard ?_ (by positivity) (by linarith)
              simpa using mul_le_mul_of_nonneg_left h1Y (by positivity)
          _ = (10 : ℝ) ^ (2 * μ) * X' * Y' ^ μ := by ring
      have h1L : (1 : ℝ) ≤ (Real.log X') ^ (2 * μ ^ 2 - μ + 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1_log (by nlinarith : (0 : ℝ) ≤ 2 * μ ^ 2 - μ + 1)
      have hCle : (10 : ℝ) ^ (2 * μ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc primClassMoment j X' Y' μ
          ≤ ((10 : ℝ) ^ (2 * μ) * (X' * Y' ^ μ)) * 1 := by linarith
        _ ≤ (C * (X' * Y' ^ μ)) * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCle hXY_nn) h1L zero_le_one (by positivity)
        _ = C * X' * Y' ^ μ * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) := by ring
    · push_neg at hY10
      by_cases hYX : Y' ≤ X'
      · have hm1 := hmid X' Y' hX' hY10 hYX
        calc primClassMoment j X' Y' μ
            ≤ (C_mid * (X' * Y' ^ μ)) * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) := by linarith
          _ ≤ (C * (X' * Y' ^ μ)) * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXY_nn) (by positivity)
          _ = C * X' * Y' ^ μ * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) := by ring
      · push_neg at hYX
        have hpv := jutila_prim_large_Y_of_pv (classSupport j X') (fun d₀ => (g d₀ : ℂ))
          hX' hYX.le hμ_pos (by linarith : ((classSupport j X').card : ℝ) ≤ 2 * X')
          (fun d₀ hd₀ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (hg d₀ hd₀).1]
            exact (hg d₀ hd₀).2.2.2)
        have heq_sum : primClassMoment j X' Y' μ =
            ∑ d₀ ∈ classSupport j X', ‖(g d₀ : ℂ)‖ ^ (2 * μ) := by
          unfold primClassMoment
          refine sum_congr rfl fun d₀ hd₀ => ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (hg d₀ hd₀).1, (hg d₀ hd₀).2.1 μ]
        have hL_mono := Real.rpow_le_rpow_of_exponent_le h1_log hexp
        have hCle : 2 * (4 : ℝ) ^ μ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        calc primClassMoment j X' Y' μ
            ≤ (2 * (4 : ℝ) ^ μ * (X' * Y' ^ μ)) * (Real.log X') ^ (2 * μ) := by rw [heq_sum]; linarith
          _ ≤ (C * (X' * Y' ^ μ)) * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCle hXY_nn) hL_mono (by positivity) (by positivity)
          _ = C * X' * Y' ^ μ * (Real.log X') ^ (2 * μ ^ 2 - μ + 1) := by ring
  by_cases hm_gold : (1 + Real.sqrt 5) / 2 < m
  · obtain ⟨C, hC, h⟩ := hlarge m hm_gold
    exact ⟨C, 2 * m ^ 2 - m + 1, hC, by nlinarith, h⟩
  · have hs5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hm_le2 : m ≤ 2 := by linarith
    obtain ⟨C₂, hC₂, h2⟩ := hlarge 2 (by linarith)
    have hpow2 : (2 : ℝ) * 2 ^ 2 - 2 + 1 = 7 := by norm_num
    refine ⟨C₂ ^ (m / 2), 7 * (m / 2), by positivity, by positivity, fun X' Y' hX' hY' => ?_⟩
    obtain ⟨g, hg⟩ := classTerm_bounds j hX' hY'
    have hX'_pos : 0 < X' := by linarith
    have hY'_pos : 0 < Y' := by linarith
    have hlog_pos : 0 < Real.log X' := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX')
    set B_val := C₂ * X' * Y' ^ (2 : ℝ) * (Real.log X') ^ (7 : ℝ)
    have h2_sum : ∑ d₀ ∈ classSupport j X', (g d₀) ^ (2 * (2 : ℝ)) ≤ B_val := by
      have heq2 : ∑ d₀ ∈ classSupport j X', (g d₀) ^ (2 * (2 : ℝ)) = primClassMoment j X' Y' 2 :=
        sum_congr rfl fun d₀ hd₀ => ((hg d₀ hd₀).2.1 2).symm
      rw [heq2]; have := h2 X' Y' hX' hY'; rwa [hpow2] at this
    have hint := JutilaClosureComplete.holder_interp_rpow (classSupport j X') g
      (fun d₀ hd₀ => (hg d₀ hd₀).1) hm hm_le2 (by positivity : 0 ≤ B_val) h2_sum
    have heq_m : primClassMoment j X' Y' m = ∑ d₀ ∈ classSupport j X', (g d₀) ^ (2 * m) :=
      sum_congr rfl fun d₀ hd₀ => (hg d₀ hd₀).2.1 m
    have hcard_pow : ((classSupport j X').card : ℝ) ^ (1 - m / 2) ≤ X' ^ (1 - m / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (classSupport_card_le_edge j hX') (by linarith)
    have hB_pow : B_val ^ (m / 2) =
        C₂ ^ (m / 2) * X' ^ (m / 2) * Y' ^ m * (Real.log X') ^ (7 * (m / 2)) := by
      dsimp [B_val]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_pos.le _),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hY'_pos.le _),
          Real.mul_rpow hC₂.le hX'_pos.le,
          ← Real.rpow_mul hY'_pos.le, ← Real.rpow_mul hlog_pos.le]
      have : (2 : ℝ) * (m / 2) = m := by ring
      rw [this]
    have hX_comb : X' ^ (1 - m / 2) * X' ^ (m / 2) = X' := by
      rw [← Real.rpow_add hX'_pos, sub_add_cancel, Real.rpow_one]
    calc primClassMoment j X' Y' m
        ≤ ((classSupport j X').card : ℝ) ^ (1 - m / 2) * B_val ^ (m / 2) := by rw [heq_m]; exact hint
      _ ≤ X' ^ (1 - m / 2) * B_val ^ (m / 2) := mul_le_mul_of_nonneg_right hcard_pow (by positivity)
      _ = C₂ ^ (m / 2) * (X' ^ (1 - m / 2) * X' ^ (m / 2)) * Y' ^ m * (Real.log X') ^ (7 * (m / 2)) := by
          rw [hB_pow]; ring
      _ = C₂ ^ (m / 2) * X' * Y' ^ m * (Real.log X') ^ (7 * (m / 2)) := by rw [hX_comb]

/-- **Borne globale sur `∑_{f ∈ Icc 3 ⌊X'⌋₊} modulusCanonContrib f Y' m` (`0 sorry`)** -/
theorem sum_modulusCanonContrib_bound (B : MinimalJutilaBackbone) (m : ℝ) (hm : 0 < m) :
    ∃ C_p c₂_p : ℝ, 0 < C_p ∧ 0 < c₂_p ∧ ∀ (X' Y' : ℝ), 3 ≤ X' → 1 ≤ Y' →
      ∑ f ∈ Icc 3 ⌊X'⌋₊, modulusCanonContrib f Y' m ≤
        C_p * X' * Y' ^ m * (Real.log X') ^ c₂_p := by
  choose C_j c₂_j hC_j hc₂_j hbound_j using fun j : Fin 6 => primClassMoment_all_Y_all_m B j m hm
  let C_p : ℝ := ∑ j : Fin 6, C_j j
  let c₂_p : ℝ := univ.sup' univ_nonempty c₂_j
  have hC_p : 0 < C_p := sum_pos (fun j _ => hC_j j) univ_nonempty
  have hc₂_p : 0 < c₂_p := lt_of_lt_of_le (hc₂_j 0) (le_sup' c₂_j (mem_univ 0))
  refine ⟨C_p, c₂_p, hC_p, hc₂_p, fun X' Y' hX' hY' => ?_⟩
  have h1_log := one_le_log_of_three_le hX'
  have hXY_nn : 0 ≤ X' * Y' ^ m := by positivity
  calc ∑ f ∈ Icc 3 ⌊X'⌋₊, modulusCanonContrib f Y' m
      ≤ ∑ j : Fin 6, primClassMoment j X' Y' m := sum_modulusCanonContrib_le_six_classes X' Y' m hX'
    _ ≤ ∑ j : Fin 6, (C_j j * (X' * Y' ^ m * (Real.log X') ^ c₂_p)) := by
        refine sum_le_sum fun j _ => ?_
        have hj := hbound_j j X' Y' hX' hY'
        have hL := Real.rpow_le_rpow_of_exponent_le h1_log (le_sup' c₂_j (mem_univ j))
        calc primClassMoment j X' Y' m
            ≤ (C_j j * (X' * Y' ^ m)) * (Real.log X') ^ (c₂_j j) := by linarith
          _ ≤ (C_j j * (X' * Y' ^ m)) * (Real.log X') ^ c₂_p :=
              mul_le_mul_of_nonneg_left hL (mul_nonneg (hC_j j).le hXY_nn)
          _ = C_j j * (X' * Y' ^ m * (Real.log X') ^ c₂_p) := by ring
    _ = C_p * X' * Y' ^ m * (Real.log X') ^ c₂_p := by rw [← sum_mul]; dsimp [C_p]; ring

/-! ### 5. Famille imprimitive générale et Théorème final `jutila_conjecture_1973_unconditional` -/

structure ImprimitiveQuadraticFamily (X : ℝ) where
  indices : Finset ℕ
  levelOf : ℕ → ℕ
  h_level : ∀ i ∈ indices, 1 ≤ levelOf i ∧ (levelOf i : ℝ) ≤ X
  charOf : ∀ i ∈ indices, ∀ [NeZero (levelOf i)], DirichletCharacter ℂ (levelOf i)
  h_quad : ∀ i (hi : i ∈ indices) [NeZero (levelOf i)],
    (charOf i hi) ^ 2 = 1 ∧ charOf i hi ≠ 1
  h_inj : ∀ i₁ (h₁ : i₁ ∈ indices) i₂ (h₂ : i₂ ∈ indices)
    [NeZero (levelOf i₁)] [NeZero (levelOf i₂)],
    levelOf i₁ = levelOf i₂ → HEq (charOf i₁ h₁) (charOf i₂ h₂) → i₁ = i₂

noncomputable def momentImprim {X : ℝ} (S : ImprimitiveQuadraticFamily X) (m : ℝ) (Y : ℝ) : ℝ :=
  ∑ i ∈ S.indices.attach,
    letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
    ‖charSum (S.charOf i.1 i.2) Y‖ ^ (2 * m)

/-- Identité entière/réelle `⌊Y⌋₊ / u = ⌊Y / u⌋₊` pour `0 ≤ Y` et `0 < u` (`0 sorry`). -/
lemma nat_floor_div_eq {Y : ℝ} (hY : 0 ≤ Y) {u : ℕ} (hu : 0 < u) :
    ⌊Y⌋₊ / u = ⌊Y / (u : ℝ)⌋₊ := by
  have hu_r : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  symm
  rw [Nat.floor_eq_iff (div_nonneg hY hu_r.le)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hu_r]
    have h1 : ((⌊Y⌋₊ / u) * u : ℕ) ≤ ⌊Y⌋₊ := Nat.div_mul_le_self ⌊Y⌋₊ u
    exact (by exact_mod_cast h1 : ((⌊Y⌋₊ / u : ℕ) : ℝ) * u ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le hY)
  · rw [div_lt_iff₀ hu_r]
    have h1 : ⌊Y⌋₊ + 1 ≤ (⌊Y⌋₊ / u + 1) * u := by
      have hdiv := Nat.div_add_mod ⌊Y⌋₊ u
      have hmod := Nat.mod_lt ⌊Y⌋₊ hu
      nlinarith
    have h2 : (⌊Y⌋₊ : ℝ) + 1 ≤ (((⌊Y⌋₊ / u : ℕ) : ℝ) + 1) * u := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one Y]

/-- Bijection multiplicative `r.primeFactors.powerset ↔ r.divisors.filter Squarefree` (`0 sorry`). -/
lemma sum_divisors_sqfree_rpow {r : ℕ} (hr : 1 ≤ r) (α : ℝ) :
    ∑ u ∈ r.divisors.filter Squarefree, (u : ℝ) ^ α =
      ∏ p ∈ r.primeFactors, (1 + (p : ℝ) ^ α) := by
  rw [ImprimitiveLiftCore.prod_one_add_eq_sum_powerset]
  symm
  refine sum_nbij (fun t => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_powerset] at ht
    have hdvd := ImprimitiveLiftCore.prod_subset_primeFactors_dvd t ht
    have hsf : Squarefree (∏ p ∈ t, p) := by
      have ht_p : ∀ p ∈ t, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (ht hp)).1
      clear hdvd ht
      induction t using Finset.induction_on with
      | empty => exact squarefree_one
      | @insert q s hqs ih =>
        have hq := ht_p q (mem_insert_self q s)
        have hs_p : ∀ p ∈ s, p.Prime := fun p hp => ht_p p (mem_insert_of_mem hp)
        rw [prod_insert hqs, Nat.squarefree_mul_iff]
        refine ⟨Nat.Coprime.prod_right fun p hp => ?_, hq.squarefree, ih hs_p⟩
        rw [hq.coprime_iff_not_dvd]; intro hqp
        have heq := (Nat.dvd_prime (hs_p p hp)).mp hqp |>.resolve_left hq.ne_one
        exact hqs (heq ▸ hp)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hsf⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [mem_coe, mem_powerset] at ht₁ ht₂
    have h1 := (ImprimitiveLiftCore.primeFactors_prod_primes t₁
      (fun p hp => (Nat.mem_primeFactors.mp (ht₁ hp)).1)).1
    have h2 := (ImprimitiveLiftCore.primeFactors_prod_primes t₂
      (fun p hp => (Nat.mem_primeFactors.mp (ht₂ hp)).1)).1
    simp only at heq; rw [← h1, ← h2, heq]
  · intro u hu
    rw [mem_coe, mem_filter, Nat.mem_divisors] at hu
    have hu_ne0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos hu.1.1 hr).ne'
    refine ⟨u.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hu.2⟩
    rw [mem_coe, mem_powerset]
    exact Nat.primeFactors_mono hu.1.1 (by omega)
  · intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert q s hqs ih =>
      intro hmem
      have hsub : s ∈ r.primeFactors.powerset :=
        mem_powerset.mpr ((Finset.subset_insert q s).trans (mem_powerset.mp hmem))
      rw [prod_insert hqs, prod_insert hqs, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg _), ih hsub]

/-- **Théorème final : Conjecture de Jutila (1973) sur tous les caractères quadratiques imprimitifs** (`0 sorry`) -/
theorem jutila_conjecture_1973_unconditional (B : MinimalJutilaBackbone)
    (m : ℝ) (hm : (1 / 2 : ℝ) < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (S : ImprimitiveQuadraticFamily X),
        momentImprim S m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂ := by
  have hm_pos : 0 < m := by linarith
  set γ : ℝ := 1 / (2 * (2 * m - 1))
  set β : ℝ := min γ (m - 1 / 2)
  have hm1 : (0:ℝ) < 2 * m - 1 := by linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hβ_pos : 0 < β := lt_min hγ_pos (by linarith)
  obtain ⟨C_p, c₂_p, hC_p, hc₂_p, hmod_bound⟩ := sum_modulusCanonContrib_bound B m hm_pos
  let N_pow : ℕ := ⌈2 * m⌉₊
  let C_bin : ℝ := (2 : ℝ) ^ N_pow
  let K_m : ℝ := 2 * Real.exp (C_bin * ∑' n : ℕ, (n : ℝ) ^ (-(1 + β)))
  have hK_pos : 0 < K_m := mul_pos two_pos (Real.exp_pos _)
  refine ⟨2 * C_p * K_m, c₂_p + 1, by positivity, by linarith, ?_⟩
  intro X Y hX hY S
  by_cases hX3 : X < 3
  · have hemp : S.indices = ∅ := by
      ext i; simp only [notMem_empty, iff_false]; intro hi
      letI : NeZero (S.levelOf i) := ⟨by have := (S.h_level i hi).1; omega⟩
      have hf3 := PolyVinogradov.three_le_conductor_of_ne_one (S.h_quad i hi).2
      have hfle := Nat.le_of_dvd (S.h_level i hi).1 (DirichletCharacter.conductor_dvd_level (S.charOf i hi))
      have hlt3 : (S.levelOf i : ℝ) < (3 : ℕ) := by push_cast; linarith [(S.h_level i hi).2]
      have : S.levelOf i < 3 := Nat.cast_lt.mp hlt3
      omega
    have h0 : momentImprim S m Y = 0 := by
      unfold momentImprim; rw [Finset.attach_eq_empty_iff.mpr hemp, sum_empty]
    rw [h0]
    have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    positivity
  · push_neg at hX3
    let rOf (i : {i // i ∈ S.indices}) : ℕ :=
      letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
      S.levelOf i.1 / (S.charOf i.1 i.2).conductor
    let fOf (i : {i // i ∈ S.indices}) : ℕ :=
      letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
      (S.charOf i.1 i.2).conductor
    let D_sf (r : ℕ) : Finset ℕ := r.divisors.filter Squarefree
    let g_m (r : ℕ) : ℝ := (∑ u ∈ D_sf r, (u : ℝ) ^ (-γ)) ^ (2 * m - 1)
    have hr_mem : ∀ i ∈ S.indices.attach, rOf i ∈ Icc 1 ⌊X / 3⌋₊ := by
      intro i _
      letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
      have hf3 := PolyVinogradov.three_le_conductor_of_ne_one (S.h_quad i.1 i.2).2
      have hdvd := DirichletCharacter.conductor_dvd_level (S.charOf i.1 i.2)
      have hle := Nat.le_of_dvd (S.h_level i.1 i.2).1 hdvd
      refine mem_Icc.mpr ⟨Nat.div_pos hle (by omega), Nat.le_floor ?_⟩
      have hfr : (fOf i : ℝ) * (rOf i : ℝ) = (S.levelOf i.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hqX := (S.h_level i.1 i.2).2
      have hf3_r : (3 : ℝ) ≤ fOf i := by exact_mod_cast hf3
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [(Nat.cast_nonneg (rOf i) : (0 : ℝ) ≤ (rOf i : ℝ))]
    -- Borne sur chaque fibre `r ∈ Icc 1 ⌊X / 3⌋₊`
    have hfiber_r : ∀ r ∈ Icc 1 ⌊X / 3⌋₊,
        ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
          (letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
           ‖charSum (S.charOf i.1 i.2) Y‖ ^ (2 * m)) ≤
        (2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p) *
          ((r : ℝ)⁻¹ * (g_m r * ∑ u ∈ D_sf r, (u : ℝ) ^ (-(m - 1 / 2)))) := by
      intro r hr
      rcases JutilaImprimitiveClosure.three_le_div_and_log_le hX3 hr with ⟨hXr3, hlogXr⟩
      rw [mem_Icc] at hr
      have hr1 : 1 ≤ r := hr.1
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      -- Étape A : Möbius + `weighted_divisor_holder` ponctuel pour chaque `i`
      have hpoint_i : ∀ i ∈ S.indices.attach.filter (fun i => rOf i = r),
          (letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
           ‖charSum (S.charOf i.1 i.2) Y‖ ^ (2 * m)) ≤
          g_m r * ∑ u ∈ (D_sf r).filter (fun u : ℕ => (u : ℝ) ≤ Y),
            (u : ℝ) ^ (1 / 2 : ℝ) * modulusCanonContrib (fOf i) (Y / u) m := by
        intro i hi
        rw [mem_filter] at hi
        letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
        set χ := S.charOf i.1 i.2
        set f := χ.conductor
        have hf3 : 3 ≤ f := PolyVinogradov.three_le_conductor_of_ne_one (S.h_quad i.1 i.2).2
        letI : NeZero f := ⟨by omega⟩
        have hdvd : f ∣ S.levelOf i.1 := DirichletCharacter.conductor_dvd_level χ
        have hfr : f * r = S.levelOf i.1 := by
          rw [← hi.2]; exact Nat.mul_div_cancel' hdvd
        set χf := χ.primitiveCharacter
        have hχf_prim : χf.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
        have hχf_sq : χf ^ 2 = 1 := by
          show (χ.primitiveCharacter) ^ 2 = 1
          rw [← DirichletCharacter.changeLevel_eq_one_iff hdvd, map_pow,
              DirichletCharacter.changeLevel_primitiveCharacter]
          exact (S.h_quad i.1 i.2).1
        have hχf_ne1 : χf ≠ 1 := fun h1 => by
          have hc := (DirichletCharacter.isPrimitive_def _).mp hχf_prim
          rw [h1, DirichletCharacter.conductor_one] at hc; omega
        have hchar_eq : ∀ n : ℕ, χ (n : ZMod (S.levelOf i.1)) =
            if Nat.Coprime n r then χf (n : ZMod f) else 0 := fun n => by
          have hch : χ = χf.changeLevel hdvd :=
            (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
          by_cases hcq : Nat.Coprime n (S.levelOf i.1)
          · have hcr : Nat.Coprime n r := hcq.coprime_dvd_right ⟨f, hfr.symm.trans (mul_comm f r)⟩
            rw [if_pos hcr]; conv_lhs => rw [hch]
            have key := DirichletCharacter.changeLevel_eq_cast_of_dvd χf hdvd
                (ZMod.unitOfCoprime n hcq)
            exact key.trans (congrArg χf (ZMod.cast_natCast hdvd n))
          · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])]
            by_cases hcr : Nat.Coprime n r
            · rw [if_pos hcr]
              have hncf : ¬ Nat.Coprime n f := fun hcf => hcq (by rw [← hfr]; exact hcf.mul_right hcr)
              rw [MulChar.map_nonunit χf (by rwa [ZMod.isUnit_iff_coprime])]
            · rw [if_neg hcr]
        have hmoeb : charSum χ Y = ∑ u ∈ D_sf r,
            (ArithmeticFunction.moebius u : ℂ) * χf (u : ZMod f) * charSum χf (Y / u) := by
          unfold charSum
          simp_rw [hchar_eq, ← sum_filter]
          rw [moebius_sieve_sum hr1 (fun n => χf (n : ZMod f))
              (fun a b => by push_cast; exact map_mul χf _ _) ⌊Y⌋₊]
          dsimp only [D_sf]
          rw [sum_filter]
          refine sum_congr rfl fun u hu => ?_
          by_cases hsf : Squarefree u
          · rw [if_pos hsf]
            have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hu) hr1
            rw [nat_floor_div_eq (by linarith) hu_pos]
          · rw [if_neg hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
        have h1_mem : 1 ∈ D_sf r :=
          mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), squarefree_one⟩
        have hpos_D : ∀ u ∈ D_sf r, 0 < u := fun u hu =>
          Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hu).1) hr1
        have htri : ‖charSum χ Y‖ ≤ ∑ u ∈ D_sf r, ‖charSum χf (Y / u)‖ := by
          rw [hmoeb]
          refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
          rw [norm_mul, norm_mul]
          have hsf_u : Squarefree u := (mem_filter.mp hu).2
          have hm1 : ‖(ArithmeticFunction.moebius u : ℂ)‖ = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hsf_u]
            push_cast; rw [norm_pow, norm_neg, norm_one, one_pow]
          have hc1 : ‖χf (u : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
          rw [hm1, one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hc1
        have hhold := ImprimitiveLiftCore.weighted_divisor_holder (D_sf r) ⟨1, h1_mem⟩ hpos_D
          (fun u => ‖charSum χf (Y / u)‖) (fun _ _ => norm_nonneg _) hm
        have hvanish : ∑ u ∈ D_sf r, (u : ℝ) ^ (1 / 2 : ℝ) * ‖charSum χf (Y / u)‖ ^ (2 * m) =
            ∑ u ∈ (D_sf r).filter (fun u : ℕ => (u : ℝ) ≤ Y),
              (u : ℝ) ^ (1 / 2 : ℝ) * ‖charSum χf (Y / u)‖ ^ (2 * m) := by
          conv_rhs => rw [Finset.sum_filter]
          refine sum_congr rfl fun u hu => ?_
          split_ifs with huY
          · rfl
          · push_neg at huY
            have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr
              (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hu).1) hr1)
            have hfl0 : ⌊Y / u⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hu_pos).mpr huY)
            have hcs0 : charSum χf (Y / u) = 0 := by unfold charSum; rw [hfl0]; simp
            rw [hcs0, norm_zero, Real.zero_rpow (by positivity : (2 * m : ℝ) ≠ 0), mul_zero]
        calc ‖charSum χ Y‖ ^ (2 * m)
            ≤ (∑ u ∈ D_sf r, ‖charSum χf (Y / u)‖) ^ (2 * m) :=
              Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)
          _ ≤ g_m r * ∑ u ∈ (D_sf r).filter (fun u : ℕ => (u : ℝ) ≤ Y),
                (u : ℝ) ^ (1 / 2 : ℝ) * ‖charSum χf (Y / u)‖ ^ (2 * m) := by
              rw [← hvanish]; exact hhold
          _ ≤ g_m r * ∑ u ∈ (D_sf r).filter (fun u : ℕ => (u : ℝ) ≤ Y),
                (u : ℝ) ^ (1 / 2 : ℝ) * modulusCanonContrib f (Y / u) m := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by dsimp only [g_m]; exact Real.rpow_nonneg (Finset.sum_nonneg fun u _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
              exact mul_le_mul_of_nonneg_left
                (norm_charSum_le_modulusCanonContrib χf hχf_prim hχf_sq hχf_ne1 (Y / u) m) (by positivity)
      -- Étape B : à `(r, f)` fixés, il y a au plus `2` indices `i` par `S.h_inj` + `KroneckerBridge` !
      have hf_maps : ∀ i ∈ S.indices.attach.filter (fun i => rOf i = r),
          fOf i ∈ Icc 3 ⌊X / r⌋₊ := by
        intro i hi; rw [mem_filter] at hi
        letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
        have hf3 := PolyVinogradov.three_le_conductor_of_ne_one (S.h_quad i.1 i.2).2
        have hdvd := DirichletCharacter.conductor_dvd_level (S.charOf i.1 i.2)
        have hfr : (fOf i : ℝ) * (r : ℝ) = (S.levelOf i.1 : ℝ) := by
          rw [← hi.2]; exact_mod_cast Nat.mul_div_cancel' hdvd
        exact mem_Icc.mpr ⟨hf3, Nat.le_floor ((le_div_iff₀ hr_pos).mpr (hfr.trans_le (S.h_level i.1 i.2).2))⟩
      have hfib2 : ∀ f ∈ Icc 3 ⌊X / r⌋₊,
          (((S.indices.attach.filter (fun i => rOf i = r)).filter (fun i => fOf i = f)).card : ℝ) ≤ 2 := by
        intro f hf
        rw [mem_Icc] at hf
        letI : NeZero f := ⟨by omega⟩
        set F_rf := (S.indices.attach.filter (fun i => rOf i = r)).filter (fun i => fOf i = f)
        suffices hnat : F_rf.card ≤ 2 by exact_mod_cast hnat
        by_contra hgt; push_neg at hgt
        obtain ⟨s3, hs3_sub, hs3_card⟩ := exists_subset_card_eq (by omega : 3 ≤ F_rf.card)
        rcases card_eq_three.mp hs3_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
        have ha : a ∈ F_rf := hs3_sub (by simp); have hb : b ∈ F_rf := hs3_sub (by simp); have hc : c ∈ F_rf := hs3_sub (by simp)
        simp only [F_rf, mem_filter] at ha hb hc
        -- Extraction du caractère primitif transporté sur `ZMod f` :
        let primF (x : {i // i ∈ S.indices}) (hxf : fOf x = f) : DirichletCharacter ℂ f :=
          letI : NeZero (S.levelOf x.1) := ⟨by have := (S.h_level x.1 x.2).1; omega⟩
          DirichletCharacter.changeLevel (dvd_of_eq hxf) (S.charOf x.1 x.2).primitiveCharacter
        have hprimF : ∀ x (hxf : fOf x = f), (primF x hxf).IsPrimitive ∧ (primF x hxf) ^ 2 = 1 := by
          intro x hxf
          letI : NeZero (S.levelOf x.1) := ⟨by have := (S.h_level x.1 x.2).1; omega⟩
          letI : NeZero f := ⟨by rw [← hxf]; exact DirichletCharacter.conductor_ne_zero _⟩
          have hp := DirichletCharacter.primitiveCharacter_isPrimitive (S.charOf x.1 x.2)
          have hs : (S.charOf x.1 x.2).primitiveCharacter ^ 2 = 1 := by
            rw [← DirichletCharacter.changeLevel_eq_one_iff (S.charOf x.1 x.2).conductor_dvd_level,
                map_pow, DirichletCharacter.changeLevel_primitiveCharacter]
            exact (S.h_quad x.1 x.2).1
          refine ⟨?_, ?_⟩
          · show (DirichletCharacter.changeLevel (dvd_of_eq hxf)
                (S.charOf x.1 x.2).primitiveCharacter).IsPrimitive
            rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel,
                (DirichletCharacter.isPrimitive_def _).mp hp]
            exact hxf
          · show (DirichletCharacter.changeLevel (dvd_of_eq hxf)
                (S.charOf x.1 x.2).primitiveCharacter) ^ 2 = 1
            rw [← map_pow, hs, map_one]
        have hinj_p : ∀ x y (hxr : rOf x = r) (hyr : rOf y = r) (hxf : fOf x = f) (hyf : fOf y = f),
            primF x hxf = primF y hyf → x = y := by
          intro x y hxr hyr hxf hyf heq_p
          letI : NeZero (S.levelOf x.1) := ⟨by have := (S.h_level x.1 x.2).1; omega⟩
          letI : NeZero (S.levelOf y.1) := ⟨by have := (S.h_level y.1 y.2).1; omega⟩
          have hq_xy : S.levelOf x.1 = S.levelOf y.1 := by
            have h1 := Nat.mul_div_cancel' (DirichletCharacter.conductor_dvd_level (S.charOf x.1 x.2))
            have h2 := Nat.mul_div_cancel' (DirichletCharacter.conductor_dvd_level (S.charOf y.1 y.2))
            change fOf x * rOf x = _ at h1; change fOf y * rOf y = _ at h2
            rw [hxf, hxr] at h1; rw [hyf, hyr] at h2; omega
          apply Subtype.ext
          refine S.h_inj x.1 x.2 y.1 y.2 hq_xy ?_
          have flx : f ∣ S.levelOf x.1 := hxf ▸ (S.charOf x.1 x.2).conductor_dvd_level
          have fly : f ∣ S.levelOf y.1 := hyf ▸ (S.charOf y.1 y.2).conductor_dvd_level
          have hxl : DirichletCharacter.changeLevel flx (primF x hxf) = S.charOf x.1 x.2 := by
            show DirichletCharacter.changeLevel flx
                (DirichletCharacter.changeLevel (dvd_of_eq hxf)
                  (S.charOf x.1 x.2).primitiveCharacter) = _
            rw [← DirichletCharacter.changeLevel_trans]
            exact DirichletCharacter.changeLevel_primitiveCharacter (S.charOf x.1 x.2)
          have hyl : DirichletCharacter.changeLevel fly (primF y hyf) = S.charOf y.1 y.2 := by
            show DirichletCharacter.changeLevel fly
                (DirichletCharacter.changeLevel (dvd_of_eq hyf)
                  (S.charOf y.1 y.2).primitiveCharacter) = _
            rw [← DirichletCharacter.changeLevel_trans]
            exact DirichletCharacter.changeLevel_primitiveCharacter (S.charOf y.1 y.2)
          have dvdheq : flx ≍ fly := by
            have e : (f ∣ S.levelOf y.1) = (f ∣ S.levelOf x.1) :=
              congrArg (fun m => f ∣ m) hq_xy.symm
            exact (heq_cast_iff_heq e flx fly).mp (heq_of_eq (Subsingleton.elim _ _))
          have h1 : (fun χ : DirichletCharacter ℂ f => DirichletCharacter.changeLevel flx χ) ≍
              (fun χ : DirichletCharacter ℂ f => DirichletCharacter.changeLevel fly χ) :=
            dcongr_heq dvdheq
              (fun _ _ _ => congrArg (fun T => DirichletCharacter ℂ f → T)
                (congrArg (DirichletCharacter ℂ) hq_xy))
              (fun _ _ => congr_arg_heq
                (fun l => (fun dl : f ∣ l => fun χ : DirichletCharacter ℂ f =>
                  DirichletCharacter.changeLevel dl χ)) hq_xy)
          have h2 : DirichletCharacter.changeLevel flx (primF x hxf) ≍
              DirichletCharacter.changeLevel fly (primF y hyf) :=
            dcongr_heq (heq_of_eq heq_p)
              (fun _ _ _ => congrArg (DirichletCharacter ℂ) hq_xy)
              (fun _ _ => h1)
          exact (heq_of_eq hxl.symm).trans (h2.trans (heq_of_eq hyl))
        have htwo : ∃ ψ₁ ψ₂ : DirichletCharacter ℂ f,
            ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ^ 2 = 1 → χ = ψ₁ ∨ χ = ψ₂ := by
          by_cases ho : Odd f
          · exact ⟨jacobiDirichletChar f, jacobiDirichletChar f, fun χ hp hs =>
              Or.inl (eq_jacobiDirichletChar_of_odd_primitive_quadratic ho χ hp hs).2⟩
          · have hev : Even f := Nat.not_odd_iff_even.mp ho
            obtain ⟨d₀, _, hodd_d0, _, hca⟩ :=
              even_primitive_quadratic_classification hev (primF a ha.2) (hprimF a ha.2).1 (hprimF a ha.2).2
            rcases hca with ⟨hq4, _⟩ | ⟨hq8, _⟩ | ⟨hq8, _⟩
            · subst hq4
              refine ⟨classCharF34 false d₀, classCharF34 false d₀, fun χ hp hs => Or.inl ?_⟩
              obtain ⟨d₁, _, _, _, ⟨hq4', hχ⟩ | ⟨hq8', _⟩ | ⟨hq8', _⟩⟩ :=
                even_primitive_quadratic_classification hev χ hp hs
              · obtain rfl : d₁ = d₀ := by omega
                have ht : hq4' = rfl := Subsingleton.elim _ _; rw [ht] at hχ; exact hχ.symm
              · exfalso; rcases hodd_d0 with ⟨k, rfl⟩; omega
              · exfalso; rcases hodd_d0 with ⟨k, rfl⟩; omega
            · subst hq8
              refine ⟨classCharF5 d₀, classCharF6 d₀, fun χ hp hs => ?_⟩
              obtain ⟨d₁, _, hodd_d1, _, ⟨hq4', _⟩ | ⟨hq8', hχ5⟩ | ⟨hq8', hχ6⟩⟩ :=
                even_primitive_quadratic_classification hev χ hp hs
              · exfalso; rcases hodd_d1 with ⟨k, rfl⟩; omega
              · obtain rfl : d₁ = d₀ := by omega
                have ht : hq8' = rfl := Subsingleton.elim _ _; rw [ht] at hχ5; exact Or.inl hχ5.symm
              · obtain rfl : d₁ = d₀ := by omega
                have ht : hq8' = rfl := Subsingleton.elim _ _; rw [ht] at hχ6; exact Or.inr hχ6.symm
            · subst hq8
              refine ⟨classCharF5 d₀, classCharF6 d₀, fun χ hp hs => ?_⟩
              obtain ⟨d₁, _, hodd_d1, _, ⟨hq4', _⟩ | ⟨hq8', hχ5⟩ | ⟨hq8', hχ6⟩⟩ :=
                even_primitive_quadratic_classification hev χ hp hs
              · exfalso; rcases hodd_d1 with ⟨k, rfl⟩; omega
              · obtain rfl : d₁ = d₀ := by omega
                have ht : hq8' = rfl := Subsingleton.elim _ _; rw [ht] at hχ5; exact Or.inl hχ5.symm
              · obtain rfl : d₁ = d₀ := by omega
                have ht : hq8' = rfl := Subsingleton.elim _ _; rw [ht] at hχ6; exact Or.inr hχ6.symm
        obtain ⟨ψ₁, ψ₂, h2c⟩ := htwo
        rcases h2c (primF a ha.2) (hprimF a ha.2).1 (hprimF a ha.2).2 with ha1 | ha2 <;>
        rcases h2c (primF b hb.2) (hprimF b hb.2).1 (hprimF b hb.2).2 with hb1 | hb2 <;>
        rcases h2c (primF c hc.2) (hprimF c hc.2).1 (hprimF c hc.2).2 with hc1 | hc2
        · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha1.trans hb1.symm))
        · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha1.trans hb1.symm))
        · exact hac (hinj_p a c ha.1.2 hc.1.2 ha.2 hc.2 (ha1.trans hc1.symm))
        · exact hbc (hinj_p b c hb.1.2 hc.1.2 hb.2 hc.2 (hb2.trans hc2.symm))
        · exact hbc (hinj_p b c hb.1.2 hc.1.2 hb.2 hc.2 (hb1.trans hc1.symm))
        · exact hac (hinj_p a c ha.1.2 hc.1.2 ha.2 hc.2 (ha2.trans hc2.symm))
        · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha2.trans hb2.symm))
        · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha2.trans hb2.symm))
      -- Échange de sommes `(i, u)` et majoration par `sum_modulusCanonContrib_bound`
      have h1_logXr := one_le_log_of_three_le hXr3
      have hlog_pow : (Real.log (X / r)) ^ c₂_p ≤ (Real.log X) ^ c₂_p :=
        Real.rpow_le_rpow (by linarith) hlogXr hc₂_p.le
      have hinner_u : ∀ u ∈ (D_sf r).filter (fun u : ℕ => (u : ℝ) ≤ Y),
          (u : ℝ) ^ (1 / 2 : ℝ) * ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
            modulusCanonContrib (fOf i) (Y / u) m ≤
          (2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p * (r : ℝ)⁻¹) * (u : ℝ) ^ (-(m - 1 / 2)) := by
        intro u hu
        rw [mem_filter] at hu; dsimp only [D_sf] at hu
        have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hu.1).1) hr1)
        have hYu1 : 1 ≤ Y / u := (one_le_div hu_pos).mpr hu.2
        have hsum_i : ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
            modulusCanonContrib (fOf i) (Y / u) m ≤
            2 * (C_p * (X / r) * (Y / u) ^ m * (Real.log X) ^ c₂_p) := by
          rw [← sum_fiberwise_of_maps_to hf_maps]
          have hfib_le : ∀ f ∈ Icc 3 ⌊X / r⌋₊,
              ∑ i ∈ (S.indices.attach.filter (fun i => rOf i = r)).filter (fun i => fOf i = f),
                modulusCanonContrib (fOf i) (Y / u) m ≤
              2 * modulusCanonContrib f (Y / u) m := fun f hf => by
            have heq_f : ∀ i ∈ (S.indices.attach.filter (fun i => rOf i = r)).filter (fun i => fOf i = f),
                modulusCanonContrib (fOf i) (Y / u) m = modulusCanonContrib f (Y / u) m :=
              fun i hi => by rw [(mem_filter.mp hi).2]
            rw [sum_congr rfl heq_f, sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hfib2 f hf) (modulusCanonContrib_nonneg f (Y / u) m)
          calc ∑ f ∈ Icc 3 ⌊X / r⌋₊, ∑ i ∈ (S.indices.attach.filter (fun i => rOf i = r)).filter (fun i => fOf i = f),
                modulusCanonContrib (fOf i) (Y / u) m
              ≤ 2 * ∑ f ∈ Icc 3 ⌊X / r⌋₊, modulusCanonContrib f (Y / u) m :=
                (sum_le_sum hfib_le).trans (by rw [← mul_sum])
            _ ≤ 2 * (C_p * (X / r) * (Y / u) ^ m * (Real.log (X / r)) ^ c₂_p) :=
                mul_le_mul_of_nonneg_left (hmod_bound (X / r) (Y / u) hXr3 hYu1) two_pos.le
            _ ≤ 2 * (C_p * (X / r) * (Y / u) ^ m * (Real.log X) ^ c₂_p) := by
                refine mul_le_mul_of_nonneg_left ?_ two_pos.le
                exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        have hYu_pow : (Y / u) ^ m = Y ^ m * (u : ℝ) ^ (-m) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (inv_nonneg.mpr hu_pos.le),
              Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le]
        have hu_comb : (u : ℝ) ^ (1 / 2 : ℝ) * (u : ℝ) ^ (-m) = (u : ℝ) ^ (-(m - 1 / 2)) := by
          rw [← Real.rpow_add hu_pos]; congr 1; ring
        calc (u : ℝ) ^ (1 / 2 : ℝ) * ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
              modulusCanonContrib (fOf i) (Y / u) m
            ≤ (u : ℝ) ^ (1 / 2 : ℝ) * (2 * (C_p * (X * (r : ℝ)⁻¹) * (Y ^ m * (u : ℝ) ^ (-m)) * (Real.log X) ^ c₂_p)) := by
              rw [← div_eq_mul_inv X, ← hYu_pow]
              exact mul_le_mul_of_nonneg_left hsum_i (by positivity)
          _ = (2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p * (r : ℝ)⁻¹) *
                ((u : ℝ) ^ (1 / 2 : ℝ) * (u : ℝ) ^ (-m)) := by ring
          _ = (2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p * (r : ℝ)⁻¹) * (u : ℝ) ^ (-(m - 1 / 2)) := by
              rw [hu_comb]
      calc ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
            (letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
             ‖charSum (S.charOf i.1 i.2) Y‖ ^ (2 * m))
          ≤ ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
              g_m r * ∑ u ∈ (D_sf r).filter (fun u : ℕ => (u : ℝ) ≤ Y),
                (u : ℝ) ^ (1 / 2 : ℝ) * modulusCanonContrib (fOf i) (Y / u) m := sum_le_sum hpoint_i
        _ = g_m r * ∑ u ∈ (D_sf r).filter (fun u : ℕ => (u : ℝ) ≤ Y),
              (u : ℝ) ^ (1 / 2 : ℝ) * ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
                modulusCanonContrib (fOf i) (Y / u) m := by
            rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
        _ ≤ g_m r * ((2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p * (r : ℝ)⁻¹) *
              ∑ u ∈ D_sf r, (u : ℝ) ^ (-(m - 1 / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [g_m]; exact Real.rpow_nonneg (Finset.sum_nonneg fun u _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
            refine (sum_le_sum hinner_u).trans ?_
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC_p.le)
                (by linarith : (0 : ℝ) ≤ X)) (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) _))
                (Real.rpow_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ X)) _))
                (inv_nonneg.mpr (Nat.cast_nonneg r)))
        _ = (2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p) *
              ((r : ℝ)⁻¹ * (g_m r * ∑ u ∈ D_sf r, (u : ℝ) ^ (-(m - 1 / 2)))) := by ring
    -- Étape C : borne sans Mertens sur `∑_{r ∈ Icc 1 ⌊X/3⌋₊} r⁻¹ * f_m(r) ≤ K_m * log X`
    let c_m (p : ℕ) : ℝ :=
      (1 + (p : ℝ) ^ (-γ)) ^ (2 * m - 1) * (1 + (p : ℝ) ^ (-(m - 1 / 2))) - 1
    have hrad : ∑ r ∈ Icc 1 ⌊X / 3⌋₊, (r : ℝ)⁻¹ * (g_m r * ∑ u ∈ D_sf r, (u : ℝ) ^ (-(m - 1 / 2))) ≤
        K_m * Real.log X := by
      have hprod_eq : ∀ r ∈ Icc 1 ⌊X / 3⌋₊,
          g_m r * ∑ u ∈ D_sf r, (u : ℝ) ^ (-(m - 1 / 2)) = ∏ p ∈ r.primeFactors, (1 + c_m p) := by
        intro r hr; rw [mem_Icc] at hr
        dsimp [g_m, D_sf]
        rw [sum_divisors_sqfree_rpow hr.1 (-γ), sum_divisors_sqfree_rpow hr.1 (-(m - 1 / 2)),
            ← Real.finsetProd_rpow _ (fun p : ℕ => 1 + (p : ℝ) ^ (-γ)) (fun p _ => by positivity) (2 * m - 1),
            ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => by dsimp [c_m]; ring
      have hc_nn : ∀ p : ℕ, p.Prime → 0 ≤ c_m p := fun p _ => by
        dsimp [c_m]
        have h1 : (1 : ℝ) ≤ (1 + (p : ℝ) ^ (-γ)) ^ (2 * m - 1) :=
          Real.one_le_rpow (by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-γ)]) (by linarith)
        have h2 : (1 : ℝ) ≤ 1 + (p : ℝ) ^ (-(m - 1 / 2)) := by
          linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-(m - 1 / 2))]
        nlinarith
      have hc_bd : ∀ p : ℕ, p.Prime → c_m p ≤ C_bin * (p : ℝ) ^ (-β) := fun p hp => by
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
        set t : ℝ := (p : ℝ) ^ (-β)
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : -β ≤ 0)
        have hp_γ : (p : ℝ) ^ (-γ) ≤ t :=
          Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_left _ _))
        have hp_m : (p : ℝ) ^ (-(m - 1 / 2)) ≤ t :=
          Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_right _ _))
        have hmul_le : (1 + (p : ℝ) ^ (-γ)) ^ (2 * m - 1) * (1 + (p : ℝ) ^ (-(m - 1 / 2))) ≤
            (1 + t) ^ N_pow := by
          have h1 : (1 + (p : ℝ) ^ (-γ)) ^ (2 * m - 1) ≤ (1 + t) ^ (2 * m - 1) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          have h2 : (1 + t) ^ (2 * m - 1) * (1 + t) = (1 + t) ^ (2 * m) := by
            rw [← Real.rpow_add_one (by linarith)]; congr 1; ring
          have h3 : (1 + t) ^ (2 * m) ≤ (1 + t) ^ N_pow := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (2 * m))
          calc (1 + (p : ℝ) ^ (-γ)) ^ (2 * m - 1) * (1 + (p : ℝ) ^ (-(m - 1 / 2)))
              ≤ (1 + t) ^ (2 * m - 1) * (1 + t) :=
                mul_le_mul h1 (by linarith) (by positivity) (by positivity)
            _ = (1 + t) ^ (2 * m) := h2
            _ ≤ (1 + t) ^ N_pow := h3
        have hbin := ImprimitiveLiftCore.one_add_pow_sub_one_le (N := N_pow) ht0 ht1
        dsimp [c_m, C_bin]; linarith
      calc ∑ r ∈ Icc 1 ⌊X / 3⌋₊, (r : ℝ)⁻¹ * (g_m r * ∑ u ∈ D_sf r, (u : ℝ) ^ (-(m - 1 / 2)))
          = ∑ r ∈ Icc 1 ⌊X / 3⌋₊, (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1 + c_m p)) :=
            sum_congr rfl fun r hr => by rw [hprod_eq r hr]
        _ ≤ ∑ r ∈ Icc 1 ⌊X⌋₊, (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, (1 + c_m p)) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => ?_)
            · intro r hr; rw [mem_Icc] at hr ⊢
              exact ⟨hr.1, hr.2.trans (Nat.floor_mono (by linarith))⟩
            · exact mul_nonneg (by positivity) (prod_nonneg fun p hp =>
                add_nonneg zero_le_one (hc_nn p (Nat.mem_primeFactors.mp hp).1))
        _ ≤ K_m * Real.log X := by
            dsimp [K_m]
            exact ImprimitiveLiftCore.mertens_free_radical_sum_le_log (by positivity) hβ_pos hX3 hc_nn hc_bd
    -- Conclusion finale : addition de `+1` à l'exposant de `log X`
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX3)
    unfold momentImprim
    rw [← sum_fiberwise_of_maps_to hr_mem]
    calc ∑ r ∈ Icc 1 ⌊X / 3⌋₊, ∑ i ∈ S.indices.attach.filter (fun i => rOf i = r),
          (letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
           ‖charSum (S.charOf i.1 i.2) Y‖ ^ (2 * m))
        ≤ (2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p) *
            ∑ r ∈ Icc 1 ⌊X / 3⌋₊, (r : ℝ)⁻¹ * (g_m r * ∑ u ∈ D_sf r, (u : ℝ) ^ (-(m - 1 / 2))) :=
          (sum_le_sum hfiber_r).trans (by rw [← mul_sum])
      _ ≤ (2 * C_p * X * Y ^ m * (Real.log X) ^ c₂_p) * (K_m * Real.log X) :=
          mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = (2 * C_p * K_m) * X * Y ^ m * ((Real.log X) ^ c₂_p * Real.log X) := by ring
      _ = (2 * C_p * K_m) * X * Y ^ m * (Real.log X) ^ (c₂_p + 1) := by
          rw [← Real.rpow_add_one hlogX_pos.ne']

/-! ## SECTION K : queue gz_mx (petits `m`) + wrappers atomes -/
/-! ### 6. Micro-Erweiterung `0 < m <= 1/2` - Hoelder-Interpolation gegen `m0 = 1` (mx1-mx3) -/

/-- **mx1a - Kardinalitaet einer `ImprimitiveQuadraticFamily` (`0 sorry`)** : fuer `X >= 3`
    gilt `|S.indices| <= 4 * X * log X`. Dekomposition `Ebene = f * r` (`f` = Conductor >= 3,
    `r` = Rest), maximal `2` primitive quadratische Zeichen pro Conductor
    (`KroneckerBridge`-Klassifikation), Summe ueber `r` via
    `JutilaSmallRealMoments.sum_two_mul_floor_div_le`. -/
theorem imprimFamily_card_le {X : ℝ} (S : ImprimitiveQuadraticFamily X) (hX : 3 ≤ X) :
    (S.indices.card : ℝ) ≤ 4 * X * Real.log X := by
  classical
  let rOf (i : {i // i ∈ S.indices}) : ℕ :=
    letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
    S.levelOf i.1 / (S.charOf i.1 i.2).conductor
  let fOf (i : {i // i ∈ S.indices}) : ℕ :=
    letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
    (S.charOf i.1 i.2).conductor
  have hr_mem : ∀ i ∈ S.indices.attach, rOf i ∈ Icc 1 ⌊X / 3⌋₊ := by
    intro i _
    letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
    have hf3 := PolyVinogradov.three_le_conductor_of_ne_one (S.h_quad i.1 i.2).2
    have hdvd := DirichletCharacter.conductor_dvd_level (S.charOf i.1 i.2)
    have hle := Nat.le_of_dvd (S.h_level i.1 i.2).1 hdvd
    refine mem_Icc.mpr ⟨Nat.div_pos hle (by omega), Nat.le_floor ?_⟩
    have hfr : ((S.charOf i.1 i.2).conductor : ℝ) * (rOf i : ℝ) =
        (S.levelOf i.1 : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hqX := (S.h_level i.1 i.2).2
    have hf3_r : (3 : ℝ) ≤ (S.charOf i.1 i.2).conductor := by exact_mod_cast hf3
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [(Nat.cast_nonneg (rOf i) : (0 : ℝ) ≤ (rOf i : ℝ))]
  have hf_maps : ∀ r ∈ Icc 1 ⌊X / 3⌋₊,
      ∀ i ∈ S.indices.attach.filter (fun i => rOf i = r),
        fOf i ∈ Icc 3 ⌊X / r⌋₊ := by
    intro r hr i hi
    rw [mem_Icc] at hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.1
    rw [mem_filter] at hi
    letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
    have hf3 := PolyVinogradov.three_le_conductor_of_ne_one (S.h_quad i.1 i.2).2
    have hdvd := DirichletCharacter.conductor_dvd_level (S.charOf i.1 i.2)
    have hfr : (fOf i : ℝ) * (r : ℝ) = (S.levelOf i.1 : ℝ) := by
      rw [← hi.2]; exact_mod_cast Nat.mul_div_cancel' hdvd
    exact mem_Icc.mpr ⟨hf3, Nat.le_floor ((le_div_iff₀ hr_pos).mpr
      (hfr.trans_le (S.h_level i.1 i.2).2))⟩
  -- `(r, f)`-Faser: hoechstens 2 primitive quadratische Zeichen pro Conductor `f`
  -- (`jacobiDirichletChar` fuer ungerade `f`, `classCharF34`/`classCharF5`/`classCharF6`
  -- sonst), und `i -> (r, f, primitives Zeichen)` ist injektiv
  -- (`S.h_inj` + `changeLevel_primitiveCharacter`).
  have hfib2 : ∀ r ∈ Icc 1 ⌊X / 3⌋₊, ∀ f ∈ Icc 3 ⌊X / r⌋₊,
      ((S.indices.attach.filter fun i => rOf i = r).filter
        fun i => fOf i = f).card ≤ 2 := by
    intro r hr f hf
    rw [mem_Icc] at hf
    letI : NeZero f := ⟨by omega⟩
    set F_rf := (S.indices.attach.filter fun i => rOf i = r).filter
      fun i => fOf i = f
    by_contra hgt; push_neg at hgt
    obtain ⟨s3, hs3_sub, hs3_card⟩ := exists_subset_card_eq (by omega : 3 ≤ F_rf.card)
    rcases card_eq_three.mp hs3_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha : a ∈ F_rf := hs3_sub (by simp)
    have hb : b ∈ F_rf := hs3_sub (by simp)
    have hc : c ∈ F_rf := hs3_sub (by simp)
    simp only [F_rf, mem_filter] at ha hb hc
    let primF (x : {i // i ∈ S.indices}) (hxf : fOf x = f) : DirichletCharacter ℂ f :=
      letI : NeZero (S.levelOf x.1) := ⟨by have := (S.h_level x.1 x.2).1; omega⟩
      DirichletCharacter.changeLevel (dvd_of_eq hxf) (S.charOf x.1 x.2).primitiveCharacter
    have hprimF : ∀ x (hxf : fOf x = f),
        (primF x hxf).IsPrimitive ∧ (primF x hxf) ^ 2 = 1 := by
      intro x hxf
      letI : NeZero (S.levelOf x.1) := ⟨by have := (S.h_level x.1 x.2).1; omega⟩
      letI : NeZero f := ⟨by rw [← hxf]; exact DirichletCharacter.conductor_ne_zero _⟩
      have hp := DirichletCharacter.primitiveCharacter_isPrimitive (S.charOf x.1 x.2)
      have hs : (S.charOf x.1 x.2).primitiveCharacter ^ 2 = 1 := by
        rw [← DirichletCharacter.changeLevel_eq_one_iff
            (S.charOf x.1 x.2).conductor_dvd_level, map_pow,
            DirichletCharacter.changeLevel_primitiveCharacter]
        exact (S.h_quad x.1 x.2).1
      refine ⟨?_, ?_⟩
      · show (DirichletCharacter.changeLevel (dvd_of_eq hxf)
            (S.charOf x.1 x.2).primitiveCharacter).IsPrimitive
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel,
            (DirichletCharacter.isPrimitive_def _).mp hp]
        exact hxf
      · show (DirichletCharacter.changeLevel (dvd_of_eq hxf)
            (S.charOf x.1 x.2).primitiveCharacter) ^ 2 = 1
        rw [← map_pow, hs, map_one]
    have hinj_p : ∀ x y (hxr : rOf x = r) (hyr : rOf y = r)
        (hxf : fOf x = f) (hyf : fOf y = f),
        primF x hxf = primF y hyf → x = y := by
      intro x y hxr hyr hxf hyf heq_p
      letI : NeZero (S.levelOf x.1) := ⟨by have := (S.h_level x.1 x.2).1; omega⟩
      letI : NeZero (S.levelOf y.1) := ⟨by have := (S.h_level y.1 y.2).1; omega⟩
      have hq_xy : S.levelOf x.1 = S.levelOf y.1 := by
        have h1 := Nat.mul_div_cancel' (DirichletCharacter.conductor_dvd_level (S.charOf x.1 x.2))
        have h2 := Nat.mul_div_cancel' (DirichletCharacter.conductor_dvd_level (S.charOf y.1 y.2))
        change fOf x * rOf x = _ at h1; change fOf y * rOf y = _ at h2
        rw [hxf, hxr] at h1; rw [hyf, hyr] at h2; omega
      apply Subtype.ext
      refine S.h_inj x.1 x.2 y.1 y.2 hq_xy ?_
      have flx : f ∣ S.levelOf x.1 := hxf ▸ (S.charOf x.1 x.2).conductor_dvd_level
      have fly : f ∣ S.levelOf y.1 := hyf ▸ (S.charOf y.1 y.2).conductor_dvd_level
      have hxl : DirichletCharacter.changeLevel flx (primF x hxf) = S.charOf x.1 x.2 := by
        show DirichletCharacter.changeLevel flx
            (DirichletCharacter.changeLevel (dvd_of_eq hxf)
              (S.charOf x.1 x.2).primitiveCharacter) = _
        rw [← DirichletCharacter.changeLevel_trans]
        exact DirichletCharacter.changeLevel_primitiveCharacter (S.charOf x.1 x.2)
      have hyl : DirichletCharacter.changeLevel fly (primF y hyf) = S.charOf y.1 y.2 := by
        show DirichletCharacter.changeLevel fly
            (DirichletCharacter.changeLevel (dvd_of_eq hyf)
              (S.charOf y.1 y.2).primitiveCharacter) = _
        rw [← DirichletCharacter.changeLevel_trans]
        exact DirichletCharacter.changeLevel_primitiveCharacter (S.charOf y.1 y.2)
      have dvdheq : flx ≍ fly := by
        have e : (f ∣ S.levelOf y.1) = (f ∣ S.levelOf x.1) :=
          congrArg (fun m => f ∣ m) hq_xy.symm
        exact (heq_cast_iff_heq e flx fly).mp (heq_of_eq (Subsingleton.elim _ _))
      have h1 : (fun χ : DirichletCharacter ℂ f => DirichletCharacter.changeLevel flx χ) ≍
          (fun χ : DirichletCharacter ℂ f => DirichletCharacter.changeLevel fly χ) :=
        dcongr_heq dvdheq
          (fun _ _ _ => congrArg (fun T => DirichletCharacter ℂ f → T)
            (congrArg (DirichletCharacter ℂ) hq_xy))
          (fun _ _ => congr_arg_heq
            (fun l => (fun dl : f ∣ l => fun χ : DirichletCharacter ℂ f =>
              DirichletCharacter.changeLevel dl χ)) hq_xy)
      have h2 : DirichletCharacter.changeLevel flx (primF x hxf) ≍
          DirichletCharacter.changeLevel fly (primF y hyf) :=
        dcongr_heq (heq_of_eq heq_p)
          (fun _ _ _ => congrArg (DirichletCharacter ℂ) hq_xy)
          (fun _ _ => h1)
      exact (heq_of_eq hxl.symm).trans (h2.trans (heq_of_eq hyl))
    have htwo : ∃ ψ₁ ψ₂ : DirichletCharacter ℂ f,
        ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ^ 2 = 1 → χ = ψ₁ ∨ χ = ψ₂ := by
      by_cases ho : Odd f
      · exact ⟨jacobiDirichletChar f, jacobiDirichletChar f, fun χ hp hs =>
          Or.inl (eq_jacobiDirichletChar_of_odd_primitive_quadratic ho χ hp hs).2⟩
      · have hev : Even f := Nat.not_odd_iff_even.mp ho
        obtain ⟨d₀, _, hodd_d0, _, hca⟩ :=
          even_primitive_quadratic_classification hev (primF a ha.2)
            (hprimF a ha.2).1 (hprimF a ha.2).2
        rcases hca with ⟨hq4, _⟩ | ⟨hq8, _⟩ | ⟨hq8, _⟩
        · subst hq4
          refine ⟨classCharF34 false d₀, classCharF34 false d₀, fun χ hp hs => Or.inl ?_⟩
          obtain ⟨d₁, _, _, _, ⟨hq4', hχ⟩ | ⟨hq8', _⟩ | ⟨hq8', _⟩⟩ :=
            even_primitive_quadratic_classification hev χ hp hs
          · obtain rfl : d₁ = d₀ := by omega
            have ht : hq4' = rfl := Subsingleton.elim _ _
            rw [ht] at hχ; exact hχ.symm
          · exfalso; rcases hodd_d0 with ⟨k, rfl⟩; omega
          · exfalso; rcases hodd_d0 with ⟨k, rfl⟩; omega
        · subst hq8
          refine ⟨classCharF5 d₀, classCharF6 d₀, fun χ hp hs => ?_⟩
          obtain ⟨d₁, _, hodd_d1, _, ⟨hq4', _⟩ | ⟨hq8', hχ5⟩ | ⟨hq8', hχ6⟩⟩ :=
            even_primitive_quadratic_classification hev χ hp hs
          · exfalso; rcases hodd_d1 with ⟨k, rfl⟩; omega
          · obtain rfl : d₁ = d₀ := by omega
            have ht : hq8' = rfl := Subsingleton.elim _ _
            rw [ht] at hχ5; exact Or.inl hχ5.symm
          · obtain rfl : d₁ = d₀ := by omega
            have ht : hq8' = rfl := Subsingleton.elim _ _
            rw [ht] at hχ6; exact Or.inr hχ6.symm
        · subst hq8
          refine ⟨classCharF5 d₀, classCharF6 d₀, fun χ hp hs => ?_⟩
          obtain ⟨d₁, _, hodd_d1, _, ⟨hq4', _⟩ | ⟨hq8', hχ5⟩ | ⟨hq8', hχ6⟩⟩ :=
            even_primitive_quadratic_classification hev χ hp hs
          · exfalso; rcases hodd_d1 with ⟨k, rfl⟩; omega
          · obtain rfl : d₁ = d₀ := by omega
            have ht : hq8' = rfl := Subsingleton.elim _ _
            rw [ht] at hχ5; exact Or.inl hχ5.symm
          · obtain rfl : d₁ = d₀ := by omega
            have ht : hq8' = rfl := Subsingleton.elim _ _
            rw [ht] at hχ6; exact Or.inr hχ6.symm
    obtain ⟨ψ₁, ψ₂, h2c⟩ := htwo
    rcases h2c (primF a ha.2) (hprimF a ha.2).1 (hprimF a ha.2).2 with ha1 | ha2 <;>
    rcases h2c (primF b hb.2) (hprimF b hb.2).1 (hprimF b hb.2).2 with hb1 | hb2 <;>
    rcases h2c (primF c hc.2) (hprimF c hc.2).1 (hprimF c hc.2).2 with hc1 | hc2
    · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha1.trans hb1.symm))
    · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha1.trans hb1.symm))
    · exact hac (hinj_p a c ha.1.2 hc.1.2 ha.2 hc.2 (ha1.trans hc1.symm))
    · exact hbc (hinj_p b c hb.1.2 hc.1.2 hb.2 hc.2 (hb2.trans hc2.symm))
    · exact hbc (hinj_p b c hb.1.2 hc.1.2 hb.2 hc.2 (hb1.trans hc1.symm))
    · exact hac (hinj_p a c ha.1.2 hc.1.2 ha.2 hc.2 (ha2.trans hc2.symm))
    · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha2.trans hb2.symm))
    · exact hab (hinj_p a b ha.1.2 hb.1.2 ha.2 hb.2 (ha2.trans hb2.symm))
  -- `r`-Faser: `<= 2 * ⌊X/r⌋` Indizes (`<= 2` pro `f` in `Icc 3 ⌊X/r⌋`).
  have hfib_r : ∀ r ∈ Icc 1 ⌊X / 3⌋₊,
      (S.indices.attach.filter fun i => rOf i = r).card ≤ 2 * ⌊X / r⌋₊ := by
    intro r hr
    rw [Finset.card_eq_sum_card_fiberwise (hf_maps r hr)]
    calc ∑ f ∈ Icc 3 ⌊X / r⌋₊,
          ((S.indices.attach.filter fun i => rOf i = r).filter fun i => fOf i = f).card
        ≤ ∑ _f ∈ Icc 3 ⌊X / r⌋₊, 2 := sum_le_sum fun f hf => hfib2 r hr f hf
      _ = (Icc 3 ⌊X / r⌋₊).card * 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ ⌊X / r⌋₊ * 2 :=
          mul_le_mul_of_nonneg_right (by rw [Nat.card_Icc]; omega) (Nat.zero_le _)
      _ = 2 * ⌊X / r⌋₊ := by ring
  have hcard_eq : S.indices.attach.card =
      ∑ r ∈ Icc 1 ⌊X / 3⌋₊, (S.indices.attach.filter fun i => rOf i = r).card :=
    Finset.card_eq_sum_card_fiberwise hr_mem
  have hnat : S.indices.card ≤ ∑ r ∈ Icc 1 ⌊X⌋₊, 2 * ⌊X / r⌋₊ := by
    rw [← Finset.card_attach, hcard_eq]
    refine (sum_le_sum fun r hr => hfib_r r hr).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => Nat.zero_le _)
    intro r hr
    rw [mem_Icc] at hr ⊢
    exact ⟨hr.1, hr.2.trans (Nat.floor_mono (by linarith))⟩
  calc (S.indices.card : ℝ)
      ≤ ((∑ r ∈ Icc 1 ⌊X⌋₊, 2 * ⌊X / r⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = ∑ r ∈ Icc 1 ⌊X⌋₊, ((2 * ⌊X / r⌋₊ : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ ≤ 4 * X * Real.log X := JutilaSmallRealMoments.sum_two_mul_floor_div_le hX

/-- **mx1 - `0 < m <= 1` auf einer imprimitiven Familie via Hoelder gegen `m0 = 1`
    (`0 sorry`)** : aus der `m = 1`-Borne
    `momentImprim S 1 Y <= C1 * X * Y * (log X)^C2` und `|S.indices| <= 4 * X * log X`
    folgt `momentImprim S m Y <= (4^(1-m) * C1^m) * X * Y^m * (log X)^(1 - m + C2 * m)`
    (`JutilaClosureComplete.holder_interp_rpow`; Pendant zu
    `JutilaSmallRealMoments.imprim_small_m_of_m_one` fuer `momentImprim`). -/
theorem momentImprim_m_le_one_of_m_one {X : ℝ} (S : ImprimitiveQuadraticFamily X)
    (hX : 3 ≤ X) {m C₁ C₂ : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hC₁ : 0 < C₁)
    (hm_one : ∀ Y : ℝ, 2 ≤ Y → momentImprim S 1 Y ≤ C₁ * X * Y * (Real.log X) ^ C₂) :
    ∀ Y : ℝ, 2 ≤ Y → momentImprim S m Y ≤
      (4 ^ (1 - m) * C₁ ^ m) * X * Y ^ m * (Real.log X) ^ (1 - m + C₂ * m) := by
  intro Y hY
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have h1_le_logX : (1 : ℝ) ≤ Real.log X := one_le_log_of_three_le hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one h1_le_logX
  set g : {i // i ∈ S.indices} → ℝ := fun i =>
    letI : NeZero (S.levelOf i.1) := ⟨by have := (S.h_level i.1 i.2).1; omega⟩
    ‖charSum (S.charOf i.1 i.2) Y‖
  have hm_eq : ∀ μ : ℝ, momentImprim S μ Y =
      ∑ i ∈ S.indices.attach, (g i) ^ (2 * μ) := fun _ => rfl
  have hB_nn : (0 : ℝ) ≤ C₁ * X * Y * (Real.log X) ^ C₂ := by positivity
  have hB := hm_one Y hY
  rw [hm_eq 1] at hB
  have hint := JutilaClosureComplete.holder_interp_rpow S.indices.attach g
    (fun i _ => norm_nonneg _) hm0 hm1 hB_nn hB
  simp only [div_one] at hint
  have hcard_pow : ((S.indices.attach.card : ℝ)) ^ (1 - m) ≤
      (4 : ℝ) ^ (1 - m) * X ^ (1 - m) * (Real.log X) ^ (1 - m) := by
    have hcard : (S.indices.attach.card : ℝ) ≤ 4 * X * Real.log X := by
      rw [Finset.card_attach]; exact imprimFamily_card_le S hX
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard
      (by linarith : 0 ≤ 1 - m)
    rw [Real.mul_rpow (by positivity) hlogX_pos.le,
        Real.mul_rpow (by norm_num) hX_pos.le] at hle
    exact hle
  have hB_pow : (C₁ * X * Y * (Real.log X) ^ C₂) ^ m =
      C₁ ^ m * X ^ m * Y ^ m * (Real.log X) ^ (C₂ * m) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlogX_pos.le _),
        Real.mul_rpow (by positivity) hY_pos.le,
        Real.mul_rpow hC₁.le hX_pos.le,
        ← Real.rpow_mul hlogX_pos.le]
  have hX_comb : X ^ (1 - m) * X ^ m = X := by
    rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
  have hlog_comb : (Real.log X) ^ (1 - m) * (Real.log X) ^ (C₂ * m) =
      (Real.log X) ^ (1 - m + C₂ * m) :=
    (Real.rpow_add hlogX_pos (1 - m) (C₂ * m)).symm
  calc momentImprim S m Y
      = ∑ i ∈ S.indices.attach, (g i) ^ (2 * m) := hm_eq m
    _ ≤ ((S.indices.attach.card : ℝ)) ^ (1 - m) *
          (C₁ * X * Y * (Real.log X) ^ C₂) ^ m := hint
    _ ≤ ((4 : ℝ) ^ (1 - m) * X ^ (1 - m) * (Real.log X) ^ (1 - m)) *
          (C₁ * X * Y * (Real.log X) ^ C₂) ^ m :=
        mul_le_mul_of_nonneg_right hcard_pow (Real.rpow_nonneg hB_nn _)
    _ = ((4 : ℝ) ^ (1 - m) * C₁ ^ m) * (X ^ (1 - m) * X ^ m) * Y ^ m *
          ((Real.log X) ^ (1 - m) * (Real.log X) ^ (C₂ * m)) := by
        rw [hB_pow]; ring
    _ = ((4 : ℝ) ^ (1 - m) * C₁ ^ m) * X * Y ^ m *
          (Real.log X) ^ (1 - m + C₂ * m) := by
        rw [hX_comb, hlog_comb]

/-- **mx2 - Conjecture de Jutila (1973), Bereich `0 < m <= 1/2` (`0 sorry`)** : gleiche
    Aussageform wie `jutila_conjecture_1973_unconditional`, Interpolation gegen den
    `m = 1`-Fall (durch `1/2 < 1` abgedeckt). -/
theorem jutila_imprim_m_le_half (B : MinimalJutilaBackbone)
    (m : ℝ) (hm0 : 0 < m) (hm1 : m ≤ (1 / 2 : ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (S : ImprimitiveQuadraticFamily X),
        momentImprim S m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hmain⟩ :=
    jutila_conjecture_1973_unconditional B 1 (by norm_num)
  have hc1' : 0 < (4 : ℝ) ^ (1 - m) * c₁ ^ m :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hc₁ _)
  have hc2' : 0 < 1 - m + c₂ * m := by have := mul_pos hc₂ hm0; linarith
  refine ⟨4 ^ (1 - m) * c₁ ^ m, 1 - m + c₂ * m, hc1', hc2', ?_⟩
  intro X Y hX hY S
  by_cases hX3 : X < 3
  · have hemp : S.indices = ∅ := by
      ext i; simp only [notMem_empty, iff_false]; intro hi
      letI : NeZero (S.levelOf i) := ⟨by have := (S.h_level i hi).1; omega⟩
      have hf3 := PolyVinogradov.three_le_conductor_of_ne_one (S.h_quad i hi).2
      have hfle := Nat.le_of_dvd (S.h_level i hi).1
        (DirichletCharacter.conductor_dvd_level (S.charOf i hi))
      have hlt3 : (S.levelOf i : ℝ) < (3 : ℕ) := by
        push_cast; linarith [(S.h_level i hi).2]
      have : S.levelOf i < 3 := Nat.cast_lt.mp hlt3
      omega
    have h0 : momentImprim S m Y = 0 := by
      unfold momentImprim; rw [Finset.attach_eq_empty_iff.mpr hemp, sum_empty]
    rw [h0]
    have : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    positivity
  · push_neg at hX3
    exact momentImprim_m_le_one_of_m_one S hX3 hm0 (by linarith) hc₁
      (fun Y' hY' => by simpa using hmain X Y' hX hY' S) Y hY

/-- **mx2 - volle `m > 0`-Abdeckung (`0 sorry`)** : `jutila_imprim_m_le_half` fuer
    `0 < m <= 1/2`, `jutila_conjecture_1973_unconditional` fuer `m > 1/2`. -/
theorem jutila_conjecture_1973_all_m (B : MinimalJutilaBackbone)
    (m : ℝ) (hm : 0 < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (S : ImprimitiveQuadraticFamily X),
        momentImprim S m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂ := by
  by_cases hle : m ≤ (1 / 2 : ℝ)
  · exact jutila_imprim_m_le_half B m hm hle
  · push_neg at hle
    exact jutila_conjecture_1973_unconditional B m hle

/-- Wrapper atomes : `jutila_conjecture_1973_unconditional` applique a
    `minimalJutilaBackbone_of_atoms A`. -/
theorem jutila_1973_unconditional_of_atoms (A : GZMergeAtoms) (m : ℝ)
    (hm : (1 / 2 : ℝ) < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (S : ImprimitiveQuadraticFamily X),
        momentImprim S m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂ :=
  jutila_conjecture_1973_unconditional (minimalJutilaBackbone_of_atoms A) m hm

/-- Wrapper atomes : `jutila_conjecture_1973_all_m` applique a
    `minimalJutilaBackbone_of_atoms A`. -/
theorem jutila_1973_all_m_of_atoms (A : GZMergeAtoms) (m : ℝ) (hm : 0 < m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (X Y : ℝ), 2 ≤ X → 2 ≤ Y →
      ∀ (S : ImprimitiveQuadraticFamily X),
        momentImprim S m Y ≤ c₁ * X * Y ^ m * (Real.log X) ^ c₂ :=
  jutila_conjecture_1973_all_m (minimalJutilaBackbone_of_atoms A) m hm

#print axioms jutila_conjecture_1973_unconditional
#print axioms jutila_conjecture_1973_all_m
#print axioms jutila_1973_unconditional_of_atoms
#print axioms jutila_1973_all_m_of_atoms

end JutilaPV.GZMerge
