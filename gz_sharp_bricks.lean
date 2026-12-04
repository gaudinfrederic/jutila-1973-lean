/-
gz_sharp_bricks.lean - briques combinatoires du passage a l'exposant sharp
`2m^2 - m` du manuscrit `jutila_moments_v2.tex`.

Ce fichier est volontairement independant de `gz_merged.lean` : il ne contient
aucune hypothese analytique nouvelle et n'utilise ni GRH ni les atomes
`GZMergeAtoms`. Les quatre briques sont :

1. l'identite du simplexe monotone et sa forme dyadique (Lemma 1.2 du papier) ;
2. le telescopage d'Abel et la decomposition en rayons `{0,1}` (Lemma 2.2) ;
3. la fonction cluster-weight `E_tot` et sa borne uniforme (Lemma 3.3) ;
4. les identites algebriques de calibration de l'exposant.

Statut : les theoremes dont la preuve finit par `sorry` sont marques
`%TODO-PASPROUVE`. Ce sont des enonces de specification candidats, alignes
avec le manuscrit mais encore non certifies ; ils ne sont pas des certificats.
Les autres theoremes sont prouves dans Mathlib. Les limites de correspondance
au manuscrit sont consignees dans `ponts/pistes/lean_audit_v2.md`.
-/

import Mathlib

open scoped BigOperators Interval
open Finset MeasureTheory Real

namespace JutilaPV.GZSharpBricks

/-! ## Brique 4 : bookkeeping algebrique -/

/-- Le coefficient correctif de bord utilise au seuil `m <= 7/4` dans le
manuscrit v2 : `A_0(m) = 4m^2 - 6m + 1`. -/
def sharpA0 (m : ℝ) : ℝ := 4 * m ^ 2 - 6 * m + 1

/-- Calibration exacte de l'exposant logarithmique : si `2m = k+a`, alors
`((k+a)^2-(k+a))/2 = 2m^2-m`. C'est l'identite utilisee a la fin de la preuve
du Lemma 1.3 du manuscrit. -/
theorem sharp_log_exponent_bookkeeping (k : ℕ) (a m : ℝ)
    (h : 2 * m = (k : ℝ) + a) :
    (((k : ℝ) + a) ^ 2 - ((k : ℝ) + a)) / 2 = 2 * m ^ 2 - m := by
  have ha : a = 2 * m - (k : ℝ) := by linarith
  rw [ha]
  ring

/-- Factorisation exacte servant de preuve elementaire a la borne `A_0`. -/
theorem eleven_quarters_sub_sharpA0 (m : ℝ) :
    (11 / 4 : ℝ) - sharpA0 m = (7 / 4 - m) * (4 * m + 1) := by
  unfold sharpA0
  ring

/-- Sur l'intervalle de travail `1 < m <= 7/4`, `A_0(m) <= 11/4`.
Attention : la borne est fausse sans borne inferieure sur `m` ; l'hypothese
`1 < m` est donc partie integrante de l'enonce. -/
theorem sharpA0_le_eleven_quarters {m : ℝ} (hm1 : 1 < m) (hm74 : m ≤ 7 / 4) :
    sharpA0 m ≤ 11 / 4 := by
  have hprod : 0 ≤ (7 / 4 - m) * (4 * m + 1) := by
    exact mul_nonneg (sub_nonneg.mpr hm74) (by linarith)
  have hfac := eleven_quarters_sub_sharpA0 m
  linarith

/-- La marge de bord explicite utilisee au seuil : `A_0(m) <= 11/4 < 3`. -/
theorem sharpA0_lt_three {m : ℝ} (hm1 : 1 < m) (hm74 : m ≤ 7 / 4) :
    sharpA0 m < 3 := by
  have h := sharpA0_le_eleven_quarters hm1 hm74
  linarith

/-! ## Brique 2 : telescopage d'Abel et decomposition en rayons -/

/-- Somme partielle indexee de `1` a `N`, celle qui intervient dans la formule
d'Abel du Corollaire maximal/BV du manuscrit. -/
def partialSumFromOne (c : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, c n

/-- Formule d'Abel discrete au sens du manuscrit :
`sum a_n c_n = a_N S_N + sum (a_n-a_{n+1}) S_n`.
Elle est demontree directement par telescopage, sans hypothese sur `a` ou `c`. -/
theorem abel_telescoping_one_to (a c : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n * c n) =
      a N * partialSumFromOne c N +
        ∑ n ∈ Finset.Icc 1 (N - 1), (a n - a (n + 1)) * partialSumFromOne c n := by
  induction N with
  | zero =>
      simp [partialSumFromOne]
  | succ N ih =>
      cases N with
      | zero =>
          simp [partialSumFromOne]
      | succ N =>
          have hsucc : (∑ n ∈ Finset.Icc 1 (N + 2), a n * c n) =
              (∑ n ∈ Finset.Icc 1 (N + 1), a n * c n) + a (N + 2) * c (N + 2) := by
            rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 + 1 by omega)]
          have hpsucc : partialSumFromOne c (N + 2) =
              partialSumFromOne c (N + 1) + c (N + 2) := by
            unfold partialSumFromOne
            rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 + 1 by omega)]
          have hsplit :
              (∑ n ∈ Finset.Icc 1 (N + 1),
                  (a n - a (n + 1)) * partialSumFromOne c n) =
                (∑ n ∈ Finset.Icc 1 N,
                  (a n - a (n + 1)) * partialSumFromOne c n) +
                  (a (N + 1) - a (N + 2)) * partialSumFromOne c (N + 1) := by
            rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega)]
          rw [hsucc, ih]
          simp only [Nat.add_sub_cancel]
          rw [hpsucc, hsplit]
          ring

/-- Increment de la decomposition en rayons pour une suite de longueur `n`,
deja rearrangee en ordre non croissant : les increments internes sont
`v r - v (r+1)` et l'increment terminal est `v (n-1)`. -/
def rayDelta (v : ℕ → ℝ) (n r : ℕ) : ℝ :=
  if r + 1 < n then v r - v (r + 1) else if r + 1 = n then v r else 0

/-- Rayon indicatrice `{0,...,r}` a la coordonnee `j`. -/
def prefixRay (r j : ℕ) : ℝ :=
  if j ≤ r then 1 else 0

/-- Si `v` est non croissante sur ses `n` premieres positions et positive, tous
ses increments de rayons sont positifs. -/
theorem rayDelta_nonneg (v : ℕ → ℝ) {n : ℕ}
    (hmono : ∀ i, i + 1 < n → v (i + 1) ≤ v i)
    (hnn : ∀ i, i < n → 0 ≤ v i) (r : ℕ) :
    0 ≤ rayDelta v n r := by
  unfold rayDelta
  split_ifs with hlt heq
  · exact sub_nonneg.mpr (hmono r hlt)
  · exact hnn r (by omega)
  · exact le_rfl

/-- Identite coordonnee de la decomposition en rayons de Lemma 2.2 :
apres rearrangement non croissant, `v j` est la somme des increments dont le
rayon contient `j`. L'enonce est volontairement sans hypothese de monotonie :
l'identite algebrique est vraie pour toute suite ; la positivite des increments
est le fait separe `rayDelta_nonneg`. -/
theorem ray_decomposition_coord (v : ℕ → ℝ) {n j : ℕ} (hj : j < n) :
    v j = ∑ r ∈ Finset.range n, rayDelta v n r * prefixRay r j := by
  have hterm : (∑ r ∈ Finset.range n, rayDelta v n r * prefixRay r j) =
      ∑ r ∈ Finset.range n, (if j ≤ r then rayDelta v n r else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold prefixRay
    by_cases hjr : j ≤ r <;> simp [hjr]
  have hset : (Finset.range n).filter (fun r => j ≤ r) = Finset.Ico j n := by
    ext r
    simp [Finset.mem_Ico, and_comm]
  have htoico : (∑ r ∈ Finset.range n, rayDelta v n r * prefixRay r j) =
      ∑ r ∈ Finset.Ico j n, rayDelta v n r := by
    rw [hterm, ← Finset.sum_filter, hset]
  have hico : (∑ r ∈ Finset.Ico j n, rayDelta v n r) = v j := by
    have hnpos : 0 < n := by omega
    have hjb : j ≤ n - 1 := by omega
    have hnrec : n - 1 + 1 = n := by omega
    conv_lhs => rw [← hnrec]
    rw [Finset.sum_Ico_succ_top hjb]
    have hinternal :
        (∑ r ∈ Finset.Ico j (n - 1), rayDelta v (n - 1 + 1) r) =
          ∑ r ∈ Finset.Ico j (n - 1), (v r - v (r + 1)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      have hrn : r + 1 < n - 1 + 1 := by omega
      unfold rayDelta
      rw [if_pos hrn]
    have hterminal : rayDelta v (n - 1 + 1) (n - 1) = v (n - 1) := by
      unfold rayDelta
      have hnot : ¬ n - 1 + 1 < n - 1 + 1 := by omega
      rw [if_neg hnot, if_pos rfl]
    have htele :
        (∑ r ∈ Finset.Ico j (n - 1), (v r - v (r + 1))) = v j - v (n - 1) := by
      have h := Finset.sum_Ico_sub (fun i => -v i) hjb
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    rw [hinternal, hterminal, htele]
    ring
  exact (htoico.trans hico).symm

/-- Forme vectorielle finie : sur les `n` premieres coordonnees, `v` est la
combinaison des rayons prefixes ponderee par `rayDelta`. -/
theorem ray_decomposition_sum (v : ℕ → ℝ) {n : ℕ} :
    ∀ j, j < n →
      v j = ∑ r ∈ Finset.range n, rayDelta v n r * prefixRay r j := by
  intro j hj
  exact ray_decomposition_coord v hj

/-- Identite des masses `l^1` pour la decomposition en rayons :
`sum_j v j = sum_r rayDelta(v,r) * (r+1)` sur le prefixe de longueur `n`. -/
theorem ray_decomposition_l1 (v : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, v j) =
      ∑ r ∈ Finset.range n, rayDelta v n r * (r + 1 : ℝ) := by
  calc
    (∑ j ∈ Finset.range n, v j)
        = ∑ j ∈ Finset.range n,
            ∑ r ∈ Finset.range n, rayDelta v n r * prefixRay r j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact ray_decomposition_coord v (Finset.mem_range.mp hj)
    _ = ∑ r ∈ Finset.range n,
            ∑ j ∈ Finset.range n, rayDelta v n r * prefixRay r j := by
          rw [Finset.sum_comm]
    _ = ∑ r ∈ Finset.range n,
            rayDelta v n r * ∑ j ∈ Finset.range n, prefixRay r j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ r ∈ Finset.range n, rayDelta v n r * (r + 1 : ℝ) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrn : r < n := Finset.mem_range.mp hr
          have hcard : (∑ j ∈ Finset.range n, prefixRay r j) = (r + 1 : ℝ) := by
            unfold prefixRay
            rw [Finset.sum_boole]
            have hfilter : (Finset.range n).filter (fun j => j ≤ r) =
                Finset.range (r + 1) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_range]
              constructor <;> intro h <;> omega
            rw [hfilter]
            simp
          rw [hcard]

/-- Consequence abstraite de Lemma 2.2 : si une fonctionnelle `E` est exactement
lineaire sur la chambre contenant les rayons prefixes, et si chaque rayon non
vide satisfait `E(1_S) <= -c |S|`, alors `E(v) <= -c ||v||_1`.
Cette version est enoncee avec la combinaison lineaire finie comme hypothese,
pour separer nettement la partie algebrique de la partie chambres/arbres. -/
theorem ray_bound_implies_weighted_bound
    (E : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (hcomb : E (fun j => ∑ r ∈ Finset.range n, rayDelta v n r * prefixRay r j) =
      ∑ r ∈ Finset.range n, rayDelta v n r * E (fun j => prefixRay r j))
    (hvdecomp : (fun j => ∑ r ∈ Finset.range n, rayDelta v n r * prefixRay r j) = v)
    (hrays : ∀ r ∈ Finset.range n,
      E (fun j => prefixRay r j) ≤ -c * (r + 1 : ℝ))
    (hΔ : ∀ r ∈ Finset.range n, 0 ≤ rayDelta v n r)
    (hdecomp_l1 : (∑ j ∈ Finset.range n, v j) =
      ∑ r ∈ Finset.range n, rayDelta v n r * (r + 1 : ℝ)) :
    E v ≤ -c * ∑ j ∈ Finset.range n, v j := by
  have hEv : E v = ∑ r ∈ Finset.range n,
      rayDelta v n r * E (fun j => prefixRay r j) := by
    conv_lhs => rw [← hvdecomp]
    exact hcomb
  have hle : (∑ r ∈ Finset.range n,
        rayDelta v n r * E (fun j => prefixRay r j)) ≤
      ∑ r ∈ Finset.range n, rayDelta v n r * (-c * (r + 1 : ℝ)) := by
    exact Finset.sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (hrays r hr) (hΔ r hr)
  calc
    E v = ∑ r ∈ Finset.range n,
        rayDelta v n r * E (fun j => prefixRay r j) := hEv
    _ ≤ ∑ r ∈ Finset.range n,
        rayDelta v n r * (-c * (r + 1 : ℝ)) := hle
    _ = -c * ∑ r ∈ Finset.range n,
        rayDelta v n r * (r + 1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    _ = -c * ∑ j ∈ Finset.range n, v j := by
      rw [← hdecomp_l1]

/-! ## Brique 1 : simplexe monotone -/

/-- Simplexe monotone `0 <= t_1 <= ... <= t_k <= T`, code ici en indices
`Fin k` croissants. La positivite est incluse pour que la mesure et les
puissances reelles soient bien controlees. -/
def monotoneSimplex (k : ℕ) (T : ℝ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ (∀ i j, i ≤ j → t i ≤ t j) ∧ (∀ i, t i ≤ T)}

/-- Premiere coordonnee du simplexe, correspondant a `t_1` du papier. -/
def firstCoord (k : ℕ) (hk : 0 < k) (t : Fin k → ℝ) : ℝ :=
  t ⟨0, hk⟩

/-- Integrande du simplexe dans l'identite FTC iteree :
`(prod_i f(t_i)) * (integral_0^{t_1} f)^a`. -/
noncomputable def simplexKernel (f : ℝ → ℝ) (k : ℕ) (hk : 0 < k) (a : ℝ)
    (t : Fin k → ℝ) : ℝ :=
  (∏ i : Fin k, f (t i)) *
    (∫ u in (0 : ℝ)..firstCoord k hk t, f u) ^ a

/-- Identite exacte du simplexe monotone, coeur du Lemma 1.2 :
pour `G(x)=integral_0^x f`, l'integrale du simplexe de
`(prod f(t_i)) G(t_1)^a` vaut
`Gamma(a+1)/Gamma(k+a+1) * G(T)^(k+a)`. -/
theorem monotone_simplex_ftc_identity
    (f : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hfcont : ContinuousOn f (Set.Icc 0 T))
    (hfnonneg : ∀ x ∈ Set.Icc 0 T, 0 ≤ f x)
    (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 1 ≤ a) :
    (∫ t in monotoneSimplex k T, simplexKernel f k hk a t) =
      (Real.Gamma (a + 1) / Real.Gamma ((k : ℝ) + a + 1)) *
        (∫ u in (0 : ℝ)..T, f u) ^ ((k : ℝ) + a) := by
  -- %TODO-PASPROUVE : recurrence en `k` sur le theoreme fondamental du calcul,
  -- avec Fubini/Tonelli sur le simplexe et derivation de `x ↦ G(x)^(a+r)`.
  sorry

/-- Shell dyadique `U_{m0}` du Lemma 1.2. Le premier shell est ferme, les
suivants sont semi-ouverts comme dans le manuscrit. -/
noncomputable def simplexShell (X : ℝ) (m0 : ℕ) : Set ℝ :=
  if m0 = 1 then
    Set.Icc 0 (Real.exp 1 / Real.log X)
  else
    Set.Ico (Real.exp ((m0 : ℝ) - 1) / Real.log X)
      (min (Real.exp (m0 : ℝ) / Real.log X) 10)

/-- Region `(u,t)` du simplexe dyadique : `u in U_{m0}` et
`u <= t_1 <= ... <= t_k <= 10`. -/
def shellSimplexRegion (X : ℝ) (m0 k : ℕ) (hk : 0 < k) :
    Set (ℝ × (Fin k → ℝ)) :=
  {p | p.1 ∈ simplexShell X m0 ∧ p.2 ∈ monotoneSimplex k 10 ∧
    p.1 ≤ firstCoord k hk p.2}

/-- Integrande dyadique `f(u)^a prod_i f(t_i)`. -/
noncomputable def shellSimplexIntegrand (f : ℝ → ℝ) (k : ℕ) (a : ℝ)
    (p : ℝ × (Fin k → ℝ)) : ℝ :=
  f p.1 ^ a * ∏ i : Fin k, f (p.2 i)

/-- Constante exacte `C_1(m)` du Lemma 1.2. -/
noncomputable def simplexC1 (m a : ℝ) : ℝ :=
  Real.Gamma (2 * m + 1) / Real.Gamma (a + 1) *
    (Real.pi ^ 2 / 6) ^ (a - 1)

/-- Forme dyadique complete du Lemma 1.2 : l'integrale simple `2m`-emplie est
majoree par la somme des integrales clusterisees sur les shells `U_{m0}`.
Les hypotheses de couverture et de decomposition sont celles du papier ;
la preuve requiert l'identite FTC exacte, Holder discret en `m0`, puis Holder
integral sur chaque shell. -/
theorem monotone_simplex_dyadic_hoelder_bound
    (f : ℝ → ℝ)
    (hfcont : ContinuousOn f (Set.Icc 0 10))
    (hfnonneg : ∀ x ∈ Set.Icc 0 10, 0 ≤ f x)
    (k K : ℕ) (hk : 0 < k) (a m X : ℝ)
    (ha1 : 1 ≤ a) (ha2 : a < 2)
    (h2m : 2 * m = (k : ℝ) + a)
    (hX : 10 ≤ X)
    (hKcover : 10 ≤ Real.exp (K : ℝ) / Real.log X) :
    (∫ t in (0 : ℝ)..10, f t) ^ (2 * m) ≤
      simplexC1 m a *
        ∑ m0 ∈ Finset.Icc 1 K,
          (m0 : ℝ) ^ (2 * (a - 1)) *
            (Real.exp (m0 : ℝ) / Real.log X) ^ (a - 1) *
            ∫ p in shellSimplexRegion X m0 k hk, shellSimplexIntegrand f k a p := by
  -- %TODO-PASPROUVE : combinaison de `monotone_simplex_ftc_identity`,
  -- de la partition `U_{m0}`, de Holder discret avec poids `m0^±2`,
  -- et de Holder integral avec la longueur des shells.
  sorry

/-! ## Brique 3 : cluster-weight -/

/-- Maximum reel sur un intervalle entier. La valeur `0` hors cas `lo <= hi`
est une convention sans importance : toutes les occurrences dans `shellD` ont
`lo <= hi`, et les vecteurs consideres sont positifs coordonnee par coordonnee. -/
noncomputable def rangeMax (v : ℕ → ℝ) (lo hi : ℕ) : ℝ :=
  if h : lo ≤ hi then
    (Finset.Icc lo hi).sup' ⟨lo, by simp [h]⟩ v
  else
    0

/-- Partie volume/Holder `P(v)` du Lemma 1.3. La coordonnee `v 0` est `m_0`
et, pour `i >= 1`, `v i` est `l_{i-1}` ; le poids de `m_0` est `a`. -/
def shellP (k : ℕ) (a : ℝ) (v : ℕ → ℝ) : ℝ :=
  a * v 0 + ∑ i ∈ Finset.Icc 1 k, v i

/-- Exposant de decroissance `D(v)` exactement comme dans le manuscrit :
les trois familles de maxima contigus sont respectivement
`max(l_0,...,l_{j-1})`, `max(m_0,l_0,...,l_{j-1})` et
`max(l_i,...,l_{j-1})`. -/
noncomputable def shellD (k : ℕ) (a : ℝ) (v : ℕ → ℝ) : ℝ :=
  (a ^ 2 / 4 + a / 2) * v 0 +
    (a / 2) * (∑ j ∈ Finset.Icc 1 k, rangeMax v 1 j) +
    (∑ j ∈ Finset.Icc 1 k,
      (a / 2 + 3 / 4 + (((j : ℝ) - 1) / 2)) * rangeMax v 0 j) +
    (1 / 2) * ∑ j ∈ Finset.Icc 1 k,
      ∑ i ∈ Finset.Icc 1 (j - 1), rangeMax v (i + 1) j

/-- Exposant total `E_tot(v) = P(v)-D(v)`. -/
noncomputable def shellETot (k : ℕ) (a : ℝ) (v : ℕ → ℝ) : ℝ :=
  shellP k a v - shellD k a v

/-- Vecteur indicatrice d'un ensemble fini d'indices naturels. -/
def indicatorVec (S : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ S then 1 else 0

/-- Norme `l^1` du prefixe de longueur `k+1`, celle du vecteur
`(m_0,l_0,...,l_{k-1})`. -/
def prefixL1 (k : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), v i

/-- Sur le support `range (k+1)`, la masse `l^1` du vecteur indicatrice est le
cardinal de `S`. -/
theorem indicator_prefixL1_eq_card (k : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (k + 1)) :
    prefixL1 k (indicatorVec S) = (S.card : ℝ) := by
  unfold prefixL1 indicatorVec
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

/-- Poids de la coordonnee `i` : `a` pour `u` (`i=0`) et `1` pour chaque
`t_i` (`i >= 1`). -/
def shellIndexWeight (a : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a else 1

/-- Indice avant le premier point de coupe : aucun `s in S` ne verifie `s <= i`.
Ces indices forment le cluster proche de zero. -/
def nearZeroIndex (S : Finset ℕ) (i : ℕ) : Prop :=
  ¬ ∃ s ∈ S, s ≤ i

open Classical in
/-- Poids du cluster proche de zero sur le prefixe `range (k+1)`. -/
noncomputable def nearZeroClusterWeight (k : ℕ) (a : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ (Finset.range (k + 1)).filter (nearZeroIndex S), shellIndexWeight a i

/-- Relation "`s` est la racine du cluster contenant `i`" : `s in S`, `s <= i`,
et aucun autre point de coupe n'appartient a `(s,i]`. Les clusters hors zero
sont donc les blocs commencant a un point de coupe et s'arretant juste avant le
point de coupe suivant. -/
def clusterRootedAt (S : Finset ℕ) (s i : ℕ) : Prop :=
  s ∈ S ∧ s ≤ i ∧ ¬ ∃ t ∈ S, s < t ∧ t ≤ i

open Classical in
/-- Poids du cluster hors zero enracine en `s in S`. -/
noncomputable def awayClusterWeight (k : ℕ) (a : ℝ) (S : Finset ℕ) (s : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range (k + 1)).filter (clusterRootedAt S s), shellIndexWeight a i

/-- Identite cluster exacte pour les vecteurs indicatrices, premiere partie du
Lemma 3.3. La somme sur `s in S` remplace la famille `W_1,...,W_q` du papier :
chaque point de coupe est la racine d'exactement un cluster hors zero. -/
theorem shellD_indicator_cluster_identity
    (k : ℕ) (a : ℝ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (k + 1)) (hSne : S.Nonempty) :
    shellD k a (indicatorVec S) =
      (((k : ℝ) + a) ^ 2 + ((k : ℝ) + a)) / 2 -
        ((nearZeroClusterWeight k a S) ^ 2 + nearZeroClusterWeight k a S) / 2 -
        (1 / 4) * ∑ s ∈ S, (awayClusterWeight k a S s) ^ 2 := by
  -- %TODO-PASPROUVE : comptage des maxima contigus sur `1_S` par blocs
  -- entre points de coupe successifs. La definition des clusters ci-dessus
  -- est une partition candidate alignee avec le papier ; l'identite reste
  -- a prouver avant de la declarer exacte.
  sorry

/-- Borne uniforme du Lemma 3.3 sur les rayons indicatrices : pour tout
`S` non vide dans `{0,...,k}`, `E_tot(1_S) <= -|S|/4`.
La condition `k = 1 -> 1 < a` code la restriction `a > 1` lorsque `k=1`
dans le manuscrit. -/
theorem cluster_weight_indicator_bound
    (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hak1 : k = 1 → 1 < a)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (k + 1)) (hSne : S.Nonempty) :
    shellETot k a (indicatorVec S) ≤ - (S.card : ℝ) / 4 := by
  -- %TODO-PASPROUVE : cas `0 notin S` par convexite et cas `0 in S` par la
  -- borne quadratique `Q_k(q) <= -(q+1)` du proof sketch de Lemma 3.3.
  sorry

/-- Borne cluster-weight pour un vecteur positif quelconque du prefixe de
longueur `k+1` : `E_tot(v) <= -||v||_1/4`. C'est la conclusion exacte utilisee
dans la somme geometrique finale du Theorem 3.4 du manuscrit. -/
theorem cluster_weight_vector_bound
    (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hak1 : k = 1 → 1 < a) (v : ℕ → ℝ)
    (hpos : ∀ i, i < k + 1 → 0 < v i) :
    shellETot k a v ≤ - (1 / 4 : ℝ) * prefixL1 k v := by
  -- %TODO-PASPROUVE : rearrangement en chambre de Cartesian tree,
  -- decomposition d'Abel en rayons `{0,1}` (Lemma 2.2), puis application de
  -- `cluster_weight_indicator_bound` rayon par rayon.
  sorry

end JutilaPV.GZSharpBricks
