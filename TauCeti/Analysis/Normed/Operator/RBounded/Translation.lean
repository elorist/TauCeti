/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Analysis.Normed.Module.TypeCotype.Kwapien
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Operator.RBounded.TypeCotype
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.Probability.RandomSums.Norm.Indicator
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.Norm.PiLp
import TauCeti.Topology.Algebra.Group.Separation

/-!
# R-bounded translations characterize Hilbert spaces

Let `μ` be a right-invariant measure on an infinite Hausdorff group `G`, finite on a neighbourhood
of each point and nonzero on nonempty open sets, for instance Lebesgue measure on `ℝ`. Every
translation `f ↦ f (· + t)` is an isometry of `Lᵖ(μ; X)`, so the family of all translations
(`TauCeti.RBounded.translations`) is uniformly bounded. It is R-bounded only in the Hilbert case:
for a Banach space `X ≠ 0`, its family bound at the second moments is finite exactly when `p = 2`
and `X` is isomorphic to a Hilbert space, for signs or phases
(`TauCeti.RBounded.unit_familyBound_translations_lt_top_iff_exists_hilbert_equiv`) and
for standard Gaussian coefficients
(`TauCeti.RBounded.gaussian_familyBound_translations_lt_top_iff_exists_hilbert_equiv`).

Both follow from Kwapień's theorem and a statement for every centered coefficient law with finite
nonzero second moment, without completeness of `X`
(`TauCeti.RBounded.familyBound_translations_lt_top_iff`): the family bound is finite exactly when
`p = 2` and `X` has type two and cotype two.

## The argument

Take a set `A` of finite nonzero measure with `n` pairwise disjoint translates `A - t i`. Random
sums of the classes `𝟙_A x i` have the cancellation of random sums of the vectors `x i` in `X`,
while random sums of the classes `𝟙_{A - t i} x i` have none. Translations by `t i` and `-t i` move
one family to the other, so an R-bound compares the two.

* For `p = 2` this compares the random norm of `x` with `(∑ i, ‖x i‖²)^{1/2}`, in both directions.
  Hence the type-two and cotype-two constants of `X` are bounded by the family bound
  (`TauCeti.RBounded.tau_le_familyBound_translations_mul`,
  `TauCeti.RBounded.cot_le_familyBound_translations_div`), and their product bounds it from above
  (`TauCeti.RBounded.familyBound_translations_two_le`).
* For `p ≠ 2` equal vectors `x i` suffice. On the common set their random norm grows as
  `n ^ (1 / 2)`. On the disjoint sets it grows at least as `n ^ (1 / p)` if `p < 2`, and is
  `o(n ^ (1 / 2))` if `p > 2`, including `p = ∞`. The last bound uses only the second moment of
  the coefficients (`MeasureTheory.MemLp.exists_lawNorm_le_of_norm_sum_smul_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.1.16, pp. 175–177.
* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972), 583–595.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

universe u

namespace TauCeti.RBounded

section Def

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Add G] [MeasurableSpace G] [MeasurableAdd G]
  (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (μ : Measure G) [μ.IsAddRightInvariant]

/-- The family of all translations `f ↦ f (· + t)`, `t : G`, on `Lᵖ(μ; X)`, for a right-invariant
measure `μ` on `G`. -/
def translations : Set (Lp X p μ →L[𝕜] Lp X p μ) :=
  Set.range fun t : G ↦
    (Lp.compMeasurePreservingₗᵢ 𝕜 (· + t) (measurePreserving_add_right μ t)).toContinuousLinearMap

variable {𝕜 X p μ}

/-- An operator on `Lᵖ(μ; X)` is a translation exactly when, for some `t`, it sends every `f` to
`s ↦ f (s + t)` almost everywhere. -/
theorem mem_translations_iff {T : Lp X p μ →L[𝕜] Lp X p μ} :
    T ∈ translations 𝕜 X p μ ↔ ∃ t : G, ∀ f : Lp X p μ, T f =ᵐ[μ] fun s ↦ f (s + t) := by
  refine ⟨?_, fun ⟨t, ht⟩ ↦ ⟨t, ContinuousLinearMap.ext fun f ↦ Lp.ext ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, fun f ↦ Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right μ t)⟩
  · exact (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right μ t)).trans (ht f).symm

/-- Translations of `Lᵖ(μ; X)` have norm at most one. -/
theorem iSup_eNorm_translations_le_one : ⨆ T ∈ translations 𝕜 X p μ, ‖T‖ₑ ≤ 1 := by
  refine iSup₂_le fun T hT ↦ ?_
  obtain ⟨t, rfl⟩ := hT
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact LinearIsometry.norm_toContinuousLinearMap_le _

end Def

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [AddGroup G] [MeasurableSpace G]
  {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure G} [μ.IsAddRightInvariant] {ν : Measure 𝕜}

section Test

variable [MeasurableAdd G] {n : ℕ} {A : Set G} {q r : ℝ≥0∞}

/-- Translates of a set of finite measure have finite measure. -/
private theorem measure_preimage_add_right_ne_top (hμA : μ A ≠ ∞) (t : G) :
    μ ((· + t) ⁻¹' A) ≠ ∞ := by
  rwa [measure_preimage_add_right]

/-- The finite test of the family of translations on indicator classes. -/
private theorem lawNorm_indicator_preimage_add_right_le [IsProbabilityMeasure ν]
    (hν : MemLp id q ν) (hF : familyBound ν r q (translations 𝕜 X p μ) ≠ ∞) {s : Fin n → Set G}
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) (t : Fin n → G) (x : Fin n → X) :
    lawNorm ν r (fun i ↦ indicatorConstLp p ((hs i).preimage (measurable_add_const (t i)))
        (measure_preimage_add_right_ne_top (hμs i) (t i)) (x i)) ≤
      familyBound ν r q (translations 𝕜 X p μ) *
        lawNorm ν q (fun i ↦ indicatorConstLp p (hs i) (hμs i) (x i)) :=
  lawNorm_le_familyBound_mul hF
    (T := fun i ↦ (Lp.compMeasurePreservingₗᵢ 𝕜 (· + t i)
      (measurePreserving_add_right μ (t i))).toContinuousLinearMap)
    (x := fun i ↦ indicatorConstLp p (hs i) (hμs i) (x i))
    (fun i ↦ ⟨t i, rfl⟩) (hν.lawNorm_ne_top _)

/-- Translations move classes `𝟙_A x i` on a common set `A` to the sets `A - t i`. -/
private theorem lawNorm_translate_le [IsProbabilityMeasure ν] (hν : MemLp id q ν)
    (hF : familyBound ν r q (translations 𝕜 X p μ) ≠ ∞)
    (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (t : Fin n → G) (x : Fin n → X) :
    lawNorm ν r (fun i ↦ indicatorConstLp p (hA.preimage (measurable_add_const (t i)))
        (measure_preimage_add_right_ne_top hA₁ (t i)) (x i)) ≤
      familyBound ν r q (translations 𝕜 X p μ) * (μ A ^ (1 / p.toReal) * lawNorm ν q x) := by
  rw [← lawNorm_indicatorConstLp hA hA₀ hA₁]
  exact lawNorm_indicator_preimage_add_right_le hν hF (fun _ ↦ hA) (fun _ ↦ hA₁) t x

/-- Translations move classes on the sets `A - t i` back to the common set `A`. -/
private theorem le_lawNorm_translate [IsProbabilityMeasure ν] (hν : MemLp id q ν)
    (hF : familyBound ν r q (translations 𝕜 X p μ) ≠ ∞)
    (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (t : Fin n → G) (x : Fin n → X) :
    μ A ^ (1 / p.toReal) * lawNorm ν r x ≤ familyBound ν r q (translations 𝕜 X p μ) *
      lawNorm ν q (fun i ↦ indicatorConstLp p (hA.preimage (measurable_add_const (t i)))
        (measure_preimage_add_right_ne_top hA₁ (t i)) (x i)) := by
  have hset (s : G) : (· + -s) ⁻¹' ((· + s) ⁻¹' A) = A := by ext; simp
  have h := lawNorm_indicator_preimage_add_right_le hν hF
    (fun i ↦ hA.preimage (measurable_add_const (t i)))
    (fun i ↦ measure_preimage_add_right_ne_top hA₁ (t i)) (fun i ↦ -t i) x
  simp only [hset] at h
  rwa [lawNorm_indicatorConstLp hA hA₀ hA₁] at h

/-- The norm of a sum of classes on disjoint translates of `A` is an `ℓᵖ` norm. -/
private theorem eNorm_sum_indicatorConstLp_translate (hp : p ≠ ∞) (hA : MeasurableSet A)
    (hA₁ : μ A ≠ ∞) {t : Fin n → G}
    (hd : Pairwise (Function.onFun Disjoint fun i ↦ (· + t i) ⁻¹' A)) (x : Fin n → X) :
    ‖∑ i, indicatorConstLp p (hA.preimage (measurable_add_const (t i)))
        (measure_preimage_add_right_ne_top hA₁ (t i)) (x i)‖ₑ =
      μ A ^ (1 / p.toReal) * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eNorm_sum_indicatorConstLp hp₀ hp _ _ hd]
  simp only [measure_preimage_add_right, ← Finset.mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), PiLp.norm_eq_sum hp',
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le]

/-- The `ℓᵖ` norm of a repeated vector, for `p < ∞`. -/
private theorem ofReal_norm_toLp_const (hp : p ≠ ∞) (n : ℕ) (v : X) :
    ENNReal.ofReal ‖WithLp.toLp p fun _ : Fin n ↦ v‖ = (n : ℝ≥0∞) ^ p.toReal⁻¹ * ‖v‖ₑ := by
  refine (congrArg ENNReal.ofReal (PiLp.norm_toLp_const (ι := Fin n) hp v)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm, Fintype.card_fin, one_div,
    ENNReal.toReal_inv, NNReal.coe_natCast, ← ENNReal.ofReal_rpow_of_nonneg n.cast_nonneg
      (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_natCast]

/-- The second-moment random norm of a repeated vector. -/
private theorem lawNorm_two_const_fin [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (n : ℕ) (v : X) :
    lawNorm ν 2 (fun _ : Fin n ↦ v) =
      eLpNorm id 2 ν * ((n : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * ‖v‖ₑ) := by
  rw [lawNorm_two_const hν h0, ofReal_norm_toLp_const (p := 2) ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat]

end Test

/-- The translations on `L²(μ; X)` have family bound at most the product of the type-two and
cotype-two constants of `X`. -/
theorem familyBound_translations_two_le [MeasurableAdd G] [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) :
    familyBound ν 2 2 (translations 𝕜 X 2 μ) ≤
      TypeCotype.tau X ν 2 2 * TypeCotype.cot X ν 2 2 := by
  have hτ := TypeCotype.tau_Lp_le (E := X) (μ := μ) (ν := ν) (p := 2) (r := 2)
    ENNReal.ofNat_ne_top le_rfl
  have hc := hν.cot_Lp_le (E := X) (μ := μ) (q := 2) (r := 2) ENNReal.ofNat_ne_top le_rfl
  rw [min_self] at hτ
  rw [max_self] at hc
  exact (familyBound_le_tau_mul_cot (r := 2)).trans <|
    (mul_le_of_le_one_right zero_le iSup_eNorm_translations_le_one).trans (mul_le_mul' hτ hc)

section Topological

variable [TopologicalSpace G] [SeparatelyContinuousAdd G] [BorelSpace G] [T2Space G] [Infinite G]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- In an infinite Hausdorff additive group there are, for every `n`, a measurable set of finite
nonzero measure and `n` pairwise disjoint translates of it. -/
private theorem exists_pairwise_disjoint_translates (μ : Measure G) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (n : ℕ) :
    ∃ (A : Set G) (t : Fin n → G), MeasurableSet A ∧ μ A ≠ 0 ∧ μ A ≠ ∞ ∧
      Pairwise (Function.onFun Disjoint fun i ↦ (· + t i) ⁻¹' A) := by
  have ht : Function.Injective fun i : Fin n ↦ Infinite.natEmbedding G i :=
    (Infinite.natEmbedding G).injective.comp Fin.val_injective
  obtain ⟨U, hU, h0U, hd⟩ := exists_isOpen_zero_mem_pairwise_disjoint_preimage_add_right ht
  obtain ⟨V, h0V, hV, hμV⟩ := μ.exists_isOpen_measure_lt_top 0
  exact ⟨U ∩ V, _, (hU.inter hV).measurableSet, (hU.inter hV).measure_ne_zero μ ⟨0, h0U, h0V⟩,
    measure_ne_top_of_subset Set.inter_subset_right hμV.ne,
    fun i j hij ↦ (hd hij).mono (Set.preimage_mono Set.inter_subset_left)
      (Set.preimage_mono Set.inter_subset_left)⟩

variable [IsProbabilityMeasure ν]

/-- **Translations on `L²(μ; X)` control type two.** The type-two constant of `X` at the second
moment is at most the family bound of the translations times the scalar second moment. -/
theorem tau_le_familyBound_translations_mul (hν : MemLp id 2 ν) :
    TypeCotype.tau X ν 2 2 ≤ familyBound ν 2 2 (translations 𝕜 X 2 μ) * eLpNorm id 2 ν := by
  refine TypeCotype.tau_le_iff.2 fun n x ↦ ?_
  rcases eq_or_ne (eLpNorm id 2 ν) 0 with hσ | hσ
  · simp [lawNorm_eq_zero_of_eLpNorm_eq_zero two_ne_zero hσ x]
  rcases eq_or_ne (familyBound ν 2 2 (translations 𝕜 X 2 μ)) ∞ with hF | hF
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [lawNorm_def]
    · have hx' : ENNReal.ofReal ‖WithLp.toLp 2 x‖ ≠ 0 := by simpa using hx
      rw [hF, ENNReal.top_mul hσ, ENNReal.top_mul hx']
      exact le_top
  obtain ⟨A, t, hA, hA₀, hA₁, hd⟩ := exists_pairwise_disjoint_translates μ n
  have hm₀ : μ A ^ (1 / (2 : ℝ≥0∞).toReal) ≠ 0 := by simp [hA₀]
  have hm₁ : μ A ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by finiteness
  have h := le_lawNorm_translate (X := X) hν hF hA hA₀ hA₁ t x
  rw [lawNorm_indicatorConstLp_of_pairwise_disjoint hν.aestronglyMeasurable _ _ hd,
    eNorm_sum_indicatorConstLp_translate (p := 2) ENNReal.ofNat_ne_top hA hA₁ hd] at h
  refine (ENNReal.mul_le_mul_iff_right hm₀ hm₁).1 (h.trans_eq ?_)
  ring

/-- **Translations on `L²(μ; X)` control cotype two.** The cotype-two constant of `X` at the second
moment is at most the family bound of the translations divided by the scalar second moment. -/
theorem cot_le_familyBound_translations_div (hν : MemLp id 2 ν) (hσ : eLpNorm id 2 ν ≠ 0) :
    TypeCotype.cot X ν 2 2 ≤ familyBound ν 2 2 (translations 𝕜 X 2 μ) / eLpNorm id 2 ν := by
  rcases eq_or_ne (familyBound ν 2 2 (translations 𝕜 X 2 μ)) ∞ with hF | hF
  · simp [hF, ENNReal.top_div, hν.eLpNorm_ne_top]
  refine (hν.cot_le_iff (ENNReal.div_ne_top hF hσ)).2 fun n x ↦ ?_
  obtain ⟨A, t, hA, hA₀, hA₁, hd⟩ := exists_pairwise_disjoint_translates μ n
  have hm₀ : μ A ^ (1 / (2 : ℝ≥0∞).toReal) ≠ 0 := by simp [hA₀]
  have hm₁ : μ A ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by finiteness
  have h := lawNorm_translate_le (X := X) hν hF hA hA₀ hA₁ t x
  rw [lawNorm_indicatorConstLp_of_pairwise_disjoint hν.aestronglyMeasurable _ _ hd,
    eNorm_sum_indicatorConstLp_translate (p := 2) ENNReal.ofNat_ne_top hA hA₁ hd] at h
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl hσ) (.inl hν.eLpNorm_ne_top)]
  refine (ENNReal.mul_le_mul_iff_right hm₀ hm₁).1 ((le_of_eq ?_).trans (h.trans_eq ?_)) <;> ring

/-- For `p < 2`, moving copies of one vector to disjoint translates produces growth `n ^ (1 / p)`
out of growth `n ^ (1 / 2)`. -/
private theorem familyBound_translations_eq_top_of_lt_two [Nontrivial X] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) (hp : p < 2) :
    familyBound ν 2 2 (translations 𝕜 X p μ) = ∞ := by
  by_contra hF
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp₁ : p ≠ ∞ := (hp.trans ENNReal.ofNat_lt_top).ne
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hσp : eLpNorm id p ν ≠ 0 := by
    rw [Ne, eLpNorm_eq_zero_iff hp₀]
    rwa [Ne, eLpNorm_eq_zero_iff two_ne_zero] at hσ
  have hp₂ : p.toReal < 2 := by simpa using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hp
  have hc : 0 < p.toReal⁻¹ - (2 : ℝ)⁻¹ :=
    sub_pos.2 (inv_strictAnti₀ (ENNReal.toReal_pos hp₀ hp₁) hp₂)
  refine ENNReal.mul_ne_top hF hν.eLpNorm_ne_top
    (ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc hσp fun n hn ↦ ?_)
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨A, t, hA, hA₀, hA₁, hd⟩ := exists_pairwise_disjoint_translates μ n
  have h := (lawNorm_mono_exponent hp.le _).trans
    (lawNorm_translate_le (X := X) hν hF hA hA₀ hA₁ t fun _ ↦ v)
  rw [lawNorm_indicatorConstLp_of_pairwise_disjoint hν.aestronglyMeasurable _ _ hd,
    eNorm_sum_indicatorConstLp_translate hp₁ hA hA₁ hd, ofReal_norm_toLp_const hp₁,
    lawNorm_two_const_fin hν h0, ← sub_add_cancel p.toReal⁻¹ (2 : ℝ)⁻¹,
    ENNReal.rpow_add _ _ hn₀ (ENNReal.natCast_ne_top n)] at h
  -- Cancel the common factor of the two sides.
  have hb₀ : μ A ^ (1 / p.toReal) * (n : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * ‖v‖ₑ ≠ 0 := by
    simp [hA₀, hA₁, hv, hn]
  have hb₁ : μ A ^ (1 / p.toReal) * (n : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * ‖v‖ₑ ≠ ∞ := by finiteness
  refine (ENNReal.mul_le_mul_iff_right hb₀ hb₁).1 ((le_of_eq ?_).trans (h.trans_eq ?_)) <;> ring

/-- Copies of one vector on disjoint translates of a set are dominated by `ℓᵖₙ`, and moving them
to a common set produces growth `n ^ (1 / 2)`. -/
private theorem exists_mul_rpow_le_familyBound_mul_lawNorm [Nontrivial X] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hF : familyBound ν 2 2 (translations 𝕜 X p μ) ≠ ∞) (n : ℕ) :
    ∃ y : Fin n → Lp X p μ, (∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ ≤ ‖WithLp.toLp p c‖) ∧
      eLpNorm id 2 ν * (n : ℝ≥0∞) ^ (2 : ℝ)⁻¹ ≤
        familyBound ν 2 2 (translations 𝕜 X p μ) * lawNorm ν 2 y := by
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  obtain ⟨A, t, hA, hA₀, hA₁, hd⟩ := exists_pairwise_disjoint_translates μ n
  set v : X := (‖w‖⁻¹ : 𝕜) • w
  have hv₁ : ‖v‖ = 1 := norm_smul_inv_norm hw
  set δ : ℝ := μ.real A ^ p.toReal⁻¹ with hδ
  have hδ₀ : 0 < δ := Real.rpow_pos_of_pos (ENNReal.toReal_pos hA₀ hA₁) _
  let a : 𝕜 := ((δ⁻¹ : ℝ) : 𝕜)
  have ha : ‖a‖ = δ⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hδ₀)]
  refine ⟨fun i ↦ indicatorConstLp p (hA.preimage (measurable_add_const (t i)))
    (measure_preimage_add_right_ne_top hA₁ (t i)) (a • v), fun c ↦ ?_, ?_⟩
  · simp only [← indicatorConstLp_smul, smul_comm (c _) a]
    refine (norm_sum_indicatorConstLp_smul_le _ _ hd (c := fun _ ↦ a) (fun i ↦ ?_)
      (WithLp.toLp p fun i ↦ c i • v)).trans (PiLp.norm_mono fun i ↦ ?_)
    · rw [measureReal_def, measure_preimage_add_right, ← measureReal_def, ← hδ, ha,
        mul_inv_cancel₀ hδ₀.ne']
    · simp [norm_smul, hv₁]
  · refine (le_of_eq ?_).trans (le_lawNorm_translate hν hF hA hA₀ hA₁ t fun _ ↦ a • v)
    have hδA : μ A ^ (1 / p.toReal) = ENNReal.ofReal δ := by
      rw [hδ, measureReal_def, ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hA₀ hA₁),
        ENNReal.ofReal_toReal hA₁, one_div]
    have hav : ENNReal.ofReal δ * ‖a • v‖ₑ = 1 := by
      rw [← ofReal_norm, norm_smul, ha, hv₁, mul_one, ← ENNReal.ofReal_mul hδ₀.le,
        mul_inv_cancel₀ hδ₀.ne', ENNReal.ofReal_one]
    rw [lawNorm_two_const_fin hν h0, hδA, mul_left_comm, mul_left_comm (ENNReal.ofReal δ), hav,
      mul_one]

/-- For `p > 2`, moving copies of one vector from disjoint translates to a common set produces
growth `n ^ (1 / 2)` out of growth `o(n ^ (1 / 2))`. -/
private theorem familyBound_translations_eq_top_of_two_lt [Nontrivial X] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) (hp : 2 < p) :
    familyBound ν 2 2 (translations 𝕜 X p μ) = ∞ := by
  by_contra hF
  set F := familyBound ν 2 2 (translations 𝕜 X p μ)
  set σ := eLpNorm id 2 ν
  have hσ₁ : σ ≠ ∞ := hν.eLpNorm_ne_top
  have hσ₂ : σ / 2 ≠ 0 := by simp [hσ]
  have hF₁ : F + 1 ≠ ∞ := by finiteness
  -- The part of size `ε n ^ (1 / 2)` can be absorbed.
  obtain ⟨K, hK⟩ := hν.exists_lawNorm_le_of_norm_sum_smul_le (F := Lp X p μ) hp.le
    (ENNReal.div_ne_zero.2 ⟨hσ₂, hF₁⟩)
  have hε : F * (σ / 2 / (F + 1)) ≤ σ / 2 :=
    (mul_le_mul_left le_self_add _).trans_eq (ENNReal.mul_div_cancel (by simp) hF₁)
  have hc : 0 < (2 : ℝ)⁻¹ - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hp₁
    · simp
    · have hp₂ : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp₁ hp
      exact sub_pos.2 (inv_strictAnti₀ two_pos hp₂)
  refine ENNReal.mul_ne_top hF (ENNReal.coe_ne_top (r := K))
    (ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc hσ₂ fun n hn ↦ ?_)
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn₁ : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  obtain ⟨y, hy, hle⟩ := exists_mul_rpow_le_familyBound_mul_lawNorm (X := X) (μ := μ) hν h0 hF n
  have h : σ / 2 * (n : ℝ≥0∞) ^ (2 : ℝ)⁻¹ ≤ F * K * (n : ℝ≥0∞) ^ p.toReal⁻¹ := by
    refine ENNReal.le_of_add_le_add_right (a := σ / 2 * (n : ℝ≥0∞) ^ (2 : ℝ)⁻¹)
      (by finiteness) ?_
    calc
      _ = σ * (n : ℝ≥0∞) ^ (2 : ℝ)⁻¹ := by rw [← add_mul, ENNReal.add_halves]
      _ ≤ F * (K * (n : ℝ≥0∞) ^ p.toReal⁻¹ + σ / 2 / (F + 1) * (n : ℝ≥0∞) ^ (2 : ℝ)⁻¹) := by
        refine hle.trans (mul_le_mul_right ?_ F)
        simpa only [ENNReal.toReal_ofNat] using hK n y hy
      _ ≤ _ := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        gcongr
  rwa [ENNReal.rpow_sub _ _ hn₀ hn₁, ← mul_div_assoc,
    ENNReal.div_le_iff_le_mul (by simp [hn₀, hn₁]) (by simp [hn₀, hn₁])]

/-- **The translation criterion through type and cotype.** For `X ≠ 0`, `1 ≤ p ≤ ∞` and a centered
coefficient law with finite nonzero second moment, the translations of `Lᵖ(μ; X)` have finite
family bound at the second moments exactly when `p = 2` and `X` has type two and cotype two. -/
theorem familyBound_translations_lt_top_iff [Nontrivial X] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) :
    familyBound ν 2 2 (translations 𝕜 X p μ) < ∞ ↔
      p = 2 ∧ TypeCotype.tau X ν 2 2 < ∞ ∧ TypeCotype.cot X ν 2 2 < ∞ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain rfl : p = 2 := by
      by_contra hp
      rcases lt_or_gt_of_ne hp with hp | hp
      · exact h.ne (familyBound_translations_eq_top_of_lt_two hν h0 hσ hp)
      · exact h.ne (familyBound_translations_eq_top_of_two_lt hν h0 hσ hp)
    exact ⟨rfl, (tau_le_familyBound_translations_mul hν).trans_lt
      (ENNReal.mul_lt_top h hν.eLpNorm_lt_top),
      (cot_le_familyBound_translations_div hν hσ).trans_lt (ENNReal.div_lt_top h.ne hσ)⟩
  · rintro ⟨rfl, hτ, hc⟩
    exact (familyBound_translations_two_le hν).trans_lt (ENNReal.mul_lt_top hτ hc)

end Topological

section Hilbert

variable [TopologicalSpace G] [SeparatelyContinuousAdd G] [BorelSpace G] [T2Space G] [Infinite G]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [CompleteSpace X] [Nontrivial X]

/-- **R-bounded translations characterize Hilbert spaces.** Let `X ≠ 0` be a Banach space and
`1 ≤ p ≤ ∞`. For sign or phase coefficients, the family of all translations of `Lᵖ(μ; X)` is
R-bounded if and only if `p = 2` and `X` is isomorphic to a Hilbert space. -/
theorem unit_familyBound_translations_lt_top_iff_exists_hilbert_equiv
    [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) :
    familyBound ν 2 2 (translations 𝕜 X p μ) < ∞ ↔
      p = 2 ∧ ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  rw [familyBound_translations_lt_top_iff (hν.memLp_id 2) hν.integral_id
    (by simp [hν.eLpNorm_id two_ne_zero]), lt_top_iff_ne_top, lt_top_iff_ne_top,
    TypeCotype.unit_type_two_and_cotype_two_iff_exists_hilbert_equiv hν]

/-- **Gaussian-bounded translations characterize Hilbert spaces.** Let `X ≠ 0` be a Banach space
and `1 ≤ p ≤ ∞`. For standard Gaussian coefficients, the family of all translations of `Lᵖ(μ; X)`
has finite family bound if and only if `p = 2` and `X` is isomorphic to a Hilbert space. -/
theorem gaussian_familyBound_translations_lt_top_iff_exists_hilbert_equiv
    (hν : IsStandardGaussianLaw ν) :
    familyBound ν 2 2 (translations 𝕜 X p μ) < ∞ ↔
      p = 2 ∧ ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  have := hν.isProbabilityMeasure
  rw [familyBound_translations_lt_top_iff (hν.memLp_id ENNReal.ofNat_ne_top) hν.integral_id
    (by simp [hν.eLpNorm_id_two]), lt_top_iff_ne_top, lt_top_iff_ne_top,
    TypeCotype.gaussian_type_two_and_cotype_two_iff_exists_hilbert_equiv hν]

end Hilbert

end TauCeti.RBounded
