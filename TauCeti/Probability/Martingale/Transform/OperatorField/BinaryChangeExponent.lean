/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.PredictableJumps
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.Transform.Normalization
import TauCeti.Probability.Martingale.Transform.OperatorField.DualBound
import TauCeti.Probability.Martingale.Transform.OperatorField.Duality
import TauCeti.Probability.Martingale.Transform.OperatorField.FiniteLevels

/-!
# Comparing strong transform bounds on binary filtrations

Let `F` be a Paley–Walsh filtration and `1 < p, q < ∞`, with conjugate exponents `p'` and `q'`.
If the operator-valued martingale transforms started at time `0` are bounded on `L^q` by `K`,
then they are bounded on `Lᵖ` by `8 (3 e + 1) (p / q + p' / q') K`
(`TauCeti.IsPaleyWalshFiltration.eLpNorm_martingaleTransform_le_of_strong_bound`).

Two estimates are combined. Binary jumps have predictable norms, so
`TauCeti.IsPaleyWalshFiltration.eLpNorm_transform_le` extrapolates the transform directly, with
the factor `2 ^ (1 + s) (3 e + 1) p p' s` relative to `K`, where `s = 1 / p + 1 / q`. The same
estimate applies to the adjoint transform from `q'` to `p'`, with `s` replaced by `2 - s`, and
duality returns to `p`. For the adjoint, the coefficients on the window are first replaced by
atom averages (`TauCeti.exists_predictable_adjoint_coefficients`), whose Banach adjoints are
strongly predictable. Thus no measurability of the adjoint coefficients is assumed. With
`a = 1 / p`, `b = 1 / q` and `D = a (1 - b) + (1 - a) b`, the smaller of the two factors is at
most `8 (3 e + 1) p p' D`, and `p p' D = p / q + p' / q'`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 3.5.4 and Lemma 3.5.15, pp. 223–234.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace TauCeti

/-- The direct binary constant is at most the comparison constant when `1 / p + 1 / q ≤ 1`. -/
private theorem binary_constant_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hs : p⁻¹ + q⁻¹ ≤ 1) :
    2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * (1 + p / q) * (p / (p - 1)) ≤
      8 * (3 * Real.exp 1 + 1) * (p / q + p / (p - 1) / (q / (q - 1))) := by
  have h₂ : (2 : ℝ) ^ (p⁻¹ + q⁻¹ + 1) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : p⁻¹ + q⁻¹ + 1 ≤ 2)).trans
      (by norm_num)
  have hp₀ : 0 < p - 1 := by linarith
  have hq₀ : 0 < q - 1 := by linarith
  -- `1 / p + 1 / q ≤ 1` means `p + q ≤ p q`, which forces `p + q ≥ 4`.
  have hpq : p + q ≤ p * q := by
    rwa [inv_add_inv (by positivity) (by positivity), div_le_one (by positivity)] at hs
  have h₄ : 4 ≤ p + q := by nlinarith [sq_nonneg (p - q)]
  have hmain : (1 + p / q) * (p / (p - 1)) ≤ 2 * (p / q + p / (p - 1) / (q / (q - 1))) := by
    have e₁ : (1 + p / q) * (p / (p - 1)) = (p + q) * p / (q * (p - 1)) := by
      field_simp
      ring
    have e₂ : 2 * (p / q + p / (p - 1) / (q / (q - 1))) =
        2 * (p + q - 2) * p / (q * (p - 1)) := by
      field_simp
      ring
    rw [e₁, e₂]
    gcongr
    linarith
  calc 2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * (1 + p / q) * (p / (p - 1))
      = 2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * ((1 + p / q) * (p / (p - 1))) := by ring
    _ ≤ 4 * (3 * Real.exp 1 + 1) * (2 * (p / q + p / (p - 1) / (q / (q - 1)))) := by
      gcongr
    _ = _ := by ring

namespace IsPaleyWalshFiltration

variable {Ω X : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m}
  {r : ℕ → Ω → Bool} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- No set of the level at time `0` splits the whole space over an earlier level. -/
private theorem isNonsplitting_univ (hF : IsPaleyWalshFiltration μ F r) (j : ℤ) :
    IsNonsplitting (F j) (F 0) μ Set.univ := by
  rw [isNonsplitting_def]
  intro B _ hB
  obtain ⟨t, ⟨S, -, rfl⟩, hBt⟩ := hF.exists_ae_eq_comap 0 B hB
  have : Subsingleton (Fin (0 : ℤ).toNat → Bool) := ⟨fun _ _ ↦ funext fun i ↦ i.elim0⟩
  induction S using Subsingleton.set_cases with
  | h0 => exact (@MeasurableSet.empty _ (F j)).eventuallyMeasurableSet.congr (by simpa using hBt)
  | h1 => exact (@MeasurableSet.univ _ (F j)).eventuallyMeasurableSet.congr (by simpa using hBt)

/-- A martingale on a cover for a Paley–Walsh filtration does not move up to time `0`. -/
private theorem ae_eq_zero_of_nonpos [CompleteSpace X] (hF : IsPaleyWalshFiltration μ F r)
    {g : ℤ → Ω → X} (hg : MartingaleOnCover g F μ) {j : ℤ} (hj : j ≤ 0) : g j =ᵐ[μ] g 0 := by
  have h := hg.ae_eq_restrict_of_isNonsplitting hj MeasurableSet.univ (hF.isNonsplitting_univ j)
  rw [Measure.restrict_univ] at h
  exact h.symm

section Transform

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {K : ℝ≥0}

omit [CompleteSpace Y] in
/-- A test that is constant up to its starting time has, up to a null set, the transform of
the same process started at time `0`. -/
private theorem martingaleTransform_ae_eq_toNat (hF : IsPaleyWalshFiltration μ F r)
    {g : ℤ → Ω → E} (hg : MartingaleOnCover g F μ) {a b : ℤ} (hab : a ≤ b)
    (hga : ∀ j ≤ a, g j = g a) :
    martingaleTransform z v a g b =ᵐ[μ] martingaleTransform z v 0 g b.toNat := by
  rcases le_or_gt a 0 with ha | ha
  · refine (martingaleTransform_ae_eq_of_constant_before ha fun j hj ↦
      hF.ae_eq_zero_of_nonpos (j := j) hg (mem_Icc.1 hj).2).trans ?_
    rcases le_or_gt 0 b with hb | hb
    · rw [Int.toNat_of_nonneg hb]
    · refine .of_forall fun ω ↦ ?_
      rw [martingaleTransform_of_le z v hb.le, Int.toNat_of_nonpos hb.le, Nat.cast_zero,
        martingaleTransform_of_le z v le_rfl]
  · rw [Int.toNat_of_nonneg (ha.le.trans hab)]
    exact .of_forall fun ω ↦ (martingaleTransform_eq_of_constant_before ha.le fun j hj ↦
      congrFun (hga j (mem_Icc.1 hj).2) ω).symm

/-- On a Paley–Walsh filtration, a strong bound for transforms started at time `0` bounds the
initial coefficient on the initial value of every martingale with an integrable initial value. -/
private theorem ae_norm_apply_le (hF : IsPaleyWalshFiltration μ F r) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hK : ∀ u : ℤ → Ω → E, MartingaleOnCover u F μ → MemLp (u 0) q μ →
      eLpNorm (martingaleTransform z v 0 u 0) q μ ≤ K * eLpNorm (u 0) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) (hf₀ : Integrable (f 0) μ) :
    ∀ᵐ ω ∂μ, ‖z ω (f 0 ω)‖ ≤ K * ‖f 0 ω‖ := by
  have := hF.iIndepFun.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hzC
  set c := ∫ ω, f 0 ω ∂μ
  have hzc := hF.ae_eq_integral (hz c).aestronglyMeasurable
    (memLp_top_of_bound ((hz c).mono (F.le 0)).aestronglyMeasurable (C * ‖c‖) (hC c)
      |>.integrable le_top)
  -- Test the bound on the constant martingale `c`.
  have hb := hK (fun _ _ ↦ c) (.const stronglyMeasurable_const fun _ ↦
    (integrable_const c).sigmaIntegrable) (memLp_const c)
  rw [funext (martingaleTransform_of_le z v (le_refl (0 : ℤ)) _), eLpNorm_congr_ae hzc,
    eLpNorm_const _ hq (IsProbabilityMeasure.ne_zero μ), eLpNorm_const _ hq
      (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, mul_one] at hb
  filter_upwards [hF.ae_eq_integral (hf.stronglyAdapted 0).aestronglyMeasurable hf₀, hzc]
    with ω h₁ h₂
  rw [h₁, h₂]
  simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) hb

omit [CompleteSpace Y] in
/-- On a Paley–Walsh filtration, a strong `L^q` bound for the transforms started at time `0`
gives the weak bound on every test that is constant up to its starting time, measured by the
running maximum. These are the tests of `TauCeti.exists_normalized_transform_coefficients`. -/
private theorem eLorentzNorm_le_of_start (hF : IsPaleyWalshFiltration μ F r) {q : ℝ≥0∞}
    (hK : ∀ (n : ℕ) (u : ℤ → Ω → E), MartingaleOnCover u F μ → MemLp (u n) q μ →
      eLpNorm (martingaleTransform z v 0 u n) q μ ≤ K * eLpNorm (u n) q μ)
    ⦃a b : ℤ⦄ (hab : a ≤ b) ⦃g : ℤ → Ω → E⦄ (hg : MartingaleOnCover g F μ)
    (hga : ∀ j ≤ a, g j = g a) (hgb : ∀ j, b ≤ j → g j = g b) (hmem : MemLp (g b) q μ) :
    eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤ K * eLpNorm (runningMax g b) q μ := by
  have hb : g (b.toNat : ℤ) = g b := by
    rcases le_or_gt 0 b with h | h
    · rw [Int.toNat_of_nonneg h]
    · rw [Int.toNat_of_nonpos h.le, Nat.cast_zero, hgb 0 h.le]
  rw [eLorentzNorm_congr_ae (hF.martingaleTransform_ae_eq_toNat hg hab hga)]
  refine eLorentzNorm_top_le_eLpNorm.trans ((hK b.toNat g hg (hb ▸ hmem)).trans ?_)
  rw [hb]
  gcongr
  exact eLpNorm_mono_eNorm hmem.aestronglyMeasurable fun ω ↦ by
    rw [eNorm_eq_self]
    exact eNorm_le_runningMax le_rfl

omit [CompleteSpace Y] in
/-- A martingale on a cover with an integrable level, stopped at that time, is a martingale. -/
private theorem exists_martingale_eq_of_le {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ)
    [IsFiniteMeasure μ] (n : ℤ) (hfn : Integrable (f n) μ) :
    ∃ g : ℤ → Ω → E, Martingale g F μ ∧ ∀ j ≤ n, g j = f j := by
  refine ⟨MeasureTheory.stoppedProcess f fun _ ↦ (n : WithTop ℤ),
    (hf.stoppedProcess (isStoppingTime_const F n)).martingale_of_forall_exists_le_integrable
      fun i ↦ ⟨max i n, le_max_left _ _, ?_⟩,
    fun j hj ↦ funext fun ω ↦ stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 hj)⟩
  have h : MeasureTheory.stoppedProcess f (fun _ ↦ (n : WithTop ℤ)) (max i n) = f n :=
    funext fun ω ↦ stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 (le_max_right _ _))
  rwa [h]

/-- **Direct extrapolation on a Paley–Walsh filtration.** A strong `L^q` bound `K` for the
transforms started at time `0` gives the strong `Lᵖ` bound
`2 ^ (1 / p + 1 / q + 1) (3 e + 1) (1 + p / q) p' K`. -/
private theorem eLpNorm_martingaleTransform_le_of_start (hF : IsPaleyWalshFiltration μ F r)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ (n : ℕ) (u : ℤ → Ω → E), MartingaleOnCover u F μ → MemLp (u n) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v 0 u n) (.ofReal q) μ ≤ K * eLpNorm (u n) (.ofReal q) μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) (n : ℕ)
    (hfn : MemLp (f n) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (p⁻¹ + q⁻¹ + 1) * (3 * Real.exp 1 + 1) * (1 + p / q) *
        (p / (p - 1))) * K * eLpNorm (f n) (.ofReal p) μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  have hq₁ : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq.le
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hq₀ : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hW := hF.eLorentzNorm_le_of_start hK
  -- Stop `f` at time `n`, so that it becomes a martingale in Mathlib's sense.
  obtain ⟨g, hg, hgf⟩ := exists_martingale_eq_of_le hf n (hfn.integrable hp₁)
  have hT : martingaleTransform z v 0 f n =ᵐ[μ] martingaleTransform z v 0 g n :=
    martingaleTransform_congr_ae (by rw [hgf 0 (by positivity)])
      fun j hj ↦ by rw [hgf j (mem_Ioc.1 hj).2]
  set L : ℝ≥0 := 2 ^ q⁻¹ * K
  have hKL : (K : ℝ) ≤ L := by
    simp only [L, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat]
    exact le_mul_of_one_le_left K.coe_nonneg (Real.one_le_rpow one_le_two (by positivity))
  have key := hF.eLpNorm_transform_le (L := L) (g := fun j ↦ martingaleTransform z v 0 g j)
    hq₀ ENNReal.ofReal_ne_top hp (fun a b hab u hu hua hub hmem ↦ by
      have hsum : (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) =
          martingaleTransform z v a u b :=
        funext fun ω ↦ by simp [martingaleTransform_apply, hua a le_rfl]
      rw [hsum]
      exact hW hab hu (fun j hj ↦ (hua j hj).trans (hua a le_rfl).symm) hub hmem)
    (by simp [L, hqr]) hg n
    (fun j hj ↦ stronglyMeasurable_martingaleTransform (fun k _ ↦ hg.stronglyAdapted k)
      (mem_Icc.1 hj).1 hz fun k _ x ↦ (hv k x).mono (F.mono (by omega)))
    (by
      filter_upwards [hF.ae_norm_apply_le hq₀ hz hzC
        (fun u hu hmem ↦ by simpa using hK 0 u hu (by simpa using hmem)) hg.martingaleOnCover
        (hg.integrable 0)] with ω hω
      rw [martingaleTransform_of_le z v le_rfl]
      exact hω.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _)))
    (fun j hj ↦ .of_forall fun ω ↦ by
      have := martingaleTransform_add_one z v (a := 0) (n := j - 1)
        (by have := (mem_Ioc.1 hj).1; omega) g ω
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_left])
    (fun j _ ↦ by
      filter_upwards [hg.martingaleOnCover.ae_eNorm_clm_apply_sub_le hv hq₁ ENNReal.ofReal_ne_top
        hW j] with ω hω
      have hL : 2 ^ ((ENNReal.ofReal q)⁻¹).toReal * (K : ℝ≥0∞) = L := by
        simp [L, hqr, ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 (zero_le_one.trans hq.le))]
      rw [hL] at hω
      simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) hω)
  rw [hgf n le_rfl, hqr] at key
  rwa [eLpNorm_congr_ae hT]

omit [CompleteSpace E] [CompleteSpace Y] in
/-- Coefficients set to zero after time `n` give the transform stopped at time `n`. -/
private theorem martingaleTransform_ite (z : Ω → E →L[ℝ] Y) (v : ℤ → Ω → E →L[ℝ] Y)
    (g : ℤ → Ω → E) (k n : ℕ) :
    martingaleTransform z (fun j ↦ if 0 < j ∧ j ≤ n then v j else 0) 0 g k =
      martingaleTransform z v 0 g (min k n : ℕ) := by
  funext ω
  simp only [martingaleTransform_apply]
  congr 1
  rw [← sum_subset (Ioc_subset_Ioc_right
    (show ((min k n : ℕ) : ℤ) ≤ k by exact_mod_cast min_le_left k n)) fun j hj hj' ↦ ?_]
  · refine sum_congr rfl fun j hj ↦ ?_
    have := mem_Ioc.1 hj
    have h : 0 < j ∧ j ≤ n := ⟨this.1, this.2.trans (by exact_mod_cast min_le_right k n)⟩
    simp only [h, and_self, ite_true]
  · have h₁ := mem_Ioc.1 hj
    have h₂ : ¬ (0 < j ∧ j ≤ (min k n : ℕ)) := fun h ↦ hj' (mem_Ioc.2 h)
    have h : ¬ (0 < j ∧ j ≤ n) := fun h ↦ h₂ ⟨h.1, by push_cast; omega⟩
    simp only [h, ite_false, zero_apply, Pi.zero_apply]

omit [CompleteSpace E] in
/-- On a window `[0, n]` of a Paley–Walsh filtration, the coefficients can be replaced by
bounded ones that are strongly predictable in operator norm, with strongly predictable adjoints,
vanish after time `n`, and give the transforms stopped at time `n`. -/
private theorem exists_window_coefficients (hF : IsPaleyWalshFiltration μ F r)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) (n : ℕ) :
    ∃ (z₁ : Ω → E →L[ℝ] Y) (v₁ : ℤ → Ω → E →L[ℝ] Y),
      StronglyMeasurable[F 0] z₁ ∧ (∀ j, StronglyMeasurable[F (j - 1)] (v₁ j)) ∧
      (∃ C : ℝ≥0, ∀ ω, ‖z₁ ω‖ ≤ C) ∧ (∀ j, ∃ C : ℝ≥0, ∀ ω, ‖v₁ j ω‖ ≤ C) ∧
      StronglyMeasurable[F 0] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (z₁ ω) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ E)) ∧
      (∀ j, StronglyMeasurable[F (j - 1)] (fun ω ↦ (ContinuousLinearMap.precomp ℝ (v₁ j ω) :
        StrongDual ℝ Y →L[ℝ] StrongDual ℝ E))) ∧
      ∀ g : ℤ → Ω → E, MartingaleOnCover g F μ → ∀ k : ℕ,
        martingaleTransform z₁ v₁ 0 g k =ᵐ[μ] martingaleTransform z v 0 g (min k n : ℕ) := by
  have := hF.iIndepFun.isProbabilityMeasure
  obtain ⟨C₀, hC₀⟩ := hzC
  choose Cv hCv using hvC
  have hcells (j : ℤ) : ∃ (k : ℕ) (D : Fin k → Set Ω), (∀ i, MeasurableSet[F j] (D i)) ∧
      Pairwise (Function.onFun Disjoint D) ∧
      ∀ A, MeasurableSet[F j] A → ∃ I : Set (Fin k), A =ᵐ[μ] ⋃ i ∈ I, D i := by
    obtain ⟨k, D, hD, hdisj, -, hae⟩ := dyadicLevel_iff.1 (hF.dyadicLevel j)
    exact ⟨2 ^ k, D, fun i ↦ (hD i).1, hdisj, hae⟩
  obtain ⟨z₁, v₁, hz₁, hv₁, hz₁K, hv₁K, hz₁', hv₁', heq⟩ :=
    exists_predictable_adjoint_coefficients (𝕜 := ℝ) (a := 0) (b := n) (K₀ := C₀.toNNReal)
      (K := fun j ↦ (Cv j).toNNReal) (hcells 0) (fun j _ ↦ hcells (j - 1))
      (fun x ↦ (hz x).aestronglyMeasurable)
      (fun x ↦ (hC₀ x).mono fun _ h ↦ h.trans (by gcongr; exact C₀.le_coe_toNNReal))
      (fun j _ x ↦ (hv j x).aestronglyMeasurable)
      (fun j _ x ↦ (hCv j x).mono fun _ h ↦ h.trans (by gcongr; exact (Cv j).le_coe_toNNReal))
  refine ⟨z₁, fun j ↦ if 0 < j ∧ j ≤ n then v₁ j else 0, hz₁, fun j ↦ ?_, ⟨_, hz₁K⟩,
    fun j ↦ ⟨(Cv j).toNNReal, fun ω ↦ ?_⟩, hz₁', fun j ↦ ?_, fun g hg k ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact hv₁ j (mem_Ioc.2 h)
    · exact stronglyMeasurable_const
  · dsimp only
    split_ifs
    · exact hv₁K j ω
    · simp
  · dsimp only
    split_ifs with h
    · exact hv₁' j (mem_Ioc.2 h)
    · simp only [Pi.zero_apply]
      exact stronglyMeasurable_const
  · rw [martingaleTransform_ite]
    exact heq g ((hg.stronglyAdapted 0).mono (F.le 0)).aestronglyMeasurable _
      (by exact_mod_cast min_le_right k n)
      fun j _ ↦ ((hg.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable

/-- **Extrapolation through the adjoint on a Paley–Walsh filtration.** A strong `L^q` bound `K` for
the transforms started at time `0` gives the strong `Lᵖ` bound
`2 ^ (1 / p' + 1 / q' + 1) (3 e + 1) (1 + p' / q') p K`, by extrapolating the adjoint
transform from `q'` to `p'`. -/
private theorem eLpNorm_martingaleTransform_le_of_adjoint (hF : IsPaleyWalshFiltration μ F r)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hK : ∀ (n : ℕ) (u : ℤ → Ω → E), MartingaleOnCover u F μ → MemLp (u n) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v 0 u n) (.ofReal q) μ ≤ K * eLpNorm (u n) (.ofReal q) μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) (n : ℕ)
    (hfn : MemLp (f n) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ ((p / (p - 1))⁻¹ + (q / (q - 1))⁻¹ + 1) * (3 * Real.exp 1 + 1) *
        (1 + p / (p - 1) / (q / (q - 1))) * (p / (p - 1) / (p / (p - 1) - 1))) * K *
          eLpNorm (f n) (.ofReal p) μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  have hq₁ : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq.le
  have hp' : 1 < p / (p - 1) := (one_lt_div (by linarith)).2 (by linarith)
  have hq' : 1 < q / (q - 1) := (one_lt_div (by linarith)).2 (by linarith)
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    ((Real.holderConjugate_iff_eq_conjExponent hp).2 rfl).ennrealOfReal
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) :=
    ((Real.holderConjugate_iff_eq_conjExponent hq).2 rfl).ennrealOfReal
  obtain ⟨z₁, v₁, hz₁, hv₁, ⟨C₀, hz₁K⟩, hv₁K, hz₁', hv₁', heq⟩ :=
    hF.exists_window_coefficients hz hzC hv hvC n
  have hz₁x (x : E) : StronglyMeasurable[F 0] fun ω ↦ z₁ ω x :=
    (ContinuousLinearMap.apply ℝ Y x).continuous.comp_stronglyMeasurable hz₁
  have hz₁C : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z₁ ω x‖ ≤ C * ‖x‖ :=
    ⟨C₀, fun x ↦ .of_forall fun ω ↦ (z₁ ω).le_of_opNorm_le (hz₁K ω) x⟩
  have hv₁x (j : ℤ) (x : E) : StronglyMeasurable[F (j - 1)] fun ω ↦ v₁ j ω x :=
    (ContinuousLinearMap.apply ℝ Y x).continuous.comp_stronglyMeasurable (hv₁ j)
  have hv₁C (j : ℤ) : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v₁ j ω x‖ ≤ C * ‖x‖ := by
    obtain ⟨C, hC⟩ := hv₁K j
    exact ⟨C, fun x ↦ .of_forall fun ω ↦ (v₁ j ω).le_of_opNorm_le (hC ω) x⟩
  -- The new transforms satisfy the bound at `q`, hence their adjoints the bound at `q'`.
  have hK₃ (k : ℕ) (g : ℤ → Ω → StrongDual ℝ Y) (hg : MartingaleOnCover g F μ)
      (hgk : MemLp (g k) (.ofReal (q / (q - 1))) μ) :=
    eLpNorm_martingaleTransform_adjoint_le_of_bound (Int.natCast_nonneg k) hz₁x hz₁C
      (fun j _ x ↦ hv₁x j x) (fun j _ ↦ hv₁C j)
      (fun l ↦ (ContinuousLinearMap.apply ℝ (StrongDual ℝ E) l).continuous
        |>.comp_stronglyMeasurable hz₁')
      (fun j _ l ↦ ((ContinuousLinearMap.apply ℝ (StrongDual ℝ E) l).continuous
        |>.comp_stronglyMeasurable (hv₁' j)).mono (F.mono (by omega)))
      (fun u hu huk ↦ by
        have hk : ((min k n : ℕ) : ℤ) ≤ k := by exact_mod_cast min_le_left k n
        rw [eLpNorm_congr_ae (heq u hu k)]
        exact (hK _ u hu (hu.memLp_of_le hk hq₁ huk)).trans
          (by gcongr; exact hu.eLpNorm_le hk hq₁)) hg hgk
  -- Extrapolate the adjoint transform from `q'` to `p'` and return to `p` by duality.
  have h := eLpNorm_martingaleTransform_le_of_adjoint_bound (Int.natCast_nonneg n) hz₁x hz₁C
    (fun j _ x ↦ hv₁x j x) (fun j _ ↦ hv₁C j)
    (fun g hg hgn ↦ hF.eLpNorm_martingaleTransform_le_of_start hp' hq'
      (fun l ↦ (ContinuousLinearMap.apply ℝ (StrongDual ℝ E) l).continuous
        |>.comp_stronglyMeasurable hz₁')
      ⟨C₀, fun l ↦ .of_forall fun ω ↦ by
        simpa [mul_comm] using
          (l.opNorm_comp_le (z₁ ω)).trans (mul_le_mul_of_nonneg_left (hz₁K ω) (norm_nonneg l))⟩
      (fun j l ↦ (ContinuousLinearMap.apply ℝ (StrongDual ℝ E) l).continuous
        |>.comp_stronglyMeasurable (hv₁' j)) hK₃ hg n hgn) hf hfn
  rwa [eLpNorm_congr_ae (heq f hf n), min_self] at h

/-- **Comparison of strong transform bounds on binary filtrations.** Let `F` be a Paley–Walsh
filtration, `1 < p, q < ∞`, and let the coefficients `z` and `v j` be measurable at time `0` and
predictable on each vector, with essential bounds. Suppose that the transforms started at time
`0` are bounded on `L^q` by `K`, on every martingale on a cover and at every time. Then they are
bounded on `Lᵖ` by `8 (3 e + 1) (p / q + p' / q') K`, where `p'` and `q'` are the conjugate
exponents. No measurability of the adjoint coefficients is assumed. -/
theorem eLpNorm_martingaleTransform_le_of_strong_bound (hF : IsPaleyWalshFiltration μ F r)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hz : ∀ x, StronglyMeasurable[F 0] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hK : ∀ (n : ℕ) (u : ℤ → Ω → E), MartingaleOnCover u F μ → MemLp (u n) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v 0 u n) (.ofReal q) μ ≤ K * eLpNorm (u n) (.ofReal q) μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) (n : ℕ)
    (hfn : MemLp (f n) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v 0 f n) (.ofReal p) μ ≤
      ENNReal.ofReal (8 * (3 * Real.exp 1 + 1) * (p / q + p / (p - 1) / (q / (q - 1)))) * K *
        eLpNorm (f n) (.ofReal p) μ := by
  -- Use the direct estimate when `1 / p + 1 / q ≤ 1`, and the adjoint one otherwise.
  rcases le_total (p⁻¹ + q⁻¹) 1 with hs | hs
  · refine (hF.eLpNorm_martingaleTransform_le_of_start hp hq hz hzC hv hK hf n hfn).trans ?_
    gcongr ENNReal.ofReal ?_ * _ * _
    exact binary_constant_le hp hq hs
  · refine (hF.eLpNorm_martingaleTransform_le_of_adjoint hp hq hz hzC hv hvC hK hf n hfn).trans ?_
    have hinv {t : ℝ} (ht : 1 < t) : (t / (t - 1))⁻¹ = 1 - t⁻¹ := by
      have : t ≠ 0 := by linarith
      field_simp
    have hcan {t : ℝ} (ht : 1 < t) : t / (t - 1) / (t / (t - 1) - 1) = t := by
      have : t - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hp' : 1 < p / (p - 1) := (one_lt_div (by linarith)).2 (by linarith)
    have hq' : 1 < q / (q - 1) := (one_lt_div (by linarith)).2 (by linarith)
    gcongr ENNReal.ofReal ?_ * _ * _
    refine (binary_constant_le hp' hq' (by rw [hinv hp, hinv hq]; linarith)).trans_eq ?_
    rw [hcan hp, hcan hq, add_comm (p / (p - 1) / (q / (q - 1)))]

end Transform

end IsPaleyWalshFiltration

end TauCeti
