/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Bounded Fourier multiplier tests on Banach-valued functions

A symbol is uniformly essentially bounded in operator norm and strongly measurable on each
vector. Operator-norm measurability is not required. Such a symbol sends every Bochner
integrable frequency datum to another integrable datum.

`FourierMultiplierBound p m C` tests the estimate with constant `C` on all inverse Fourier
transforms of integrable data that belong to `Lᵖ`. Its sum and composition rules retain this
entire core; in particular composition does not require the intermediate physical-space
function to be integrable. Constant symbols give the usual fibrewise continuous linear maps.
Symbols and their bounds depend only on almost-everywhere equality.

The intended fibres are complex Banach spaces. The predicates are also defined for normed
spaces, but the Bochner integral convention on incomplete spaces must then be taken into account.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- An operator-valued Fourier symbol has a uniform essential operator-norm bound and
almost-everywhere strongly measurable orbits on each fixed vector. -/
def IsFourierSymbol (m : V → X →L[ℂ] Y) : Prop :=
  (∃ B : ℝ, ∀ᵐ ξ ∂(volume : Measure V), ‖m ξ‖ ≤ B) ∧
    ∀ x, AEStronglyMeasurable (fun ξ ↦ m ξ x) volume

variable {m n : V → X →L[ℂ] Y} {p : ℝ≥0∞} {C D : ℝ≥0}

/-- Characterization of bounded, strongly measurable Fourier symbols. -/
theorem isFourierSymbol_iff : IsFourierSymbol m ↔
    (∃ B : ℝ, ∀ᵐ ξ ∂(volume : Measure V), ‖m ξ‖ ≤ B) ∧
      ∀ x, AEStronglyMeasurable (fun ξ ↦ m ξ x) volume := (Iff.rfl)

/-- Multiplication by a symbol preserves Bochner integrability of frequency data. -/
theorem IsFourierSymbol.integrable_apply (hm : IsFourierSymbol m) {a : V → X}
    (ha : Integrable a) : Integrable (fun ξ ↦ m ξ (a ξ)) := by
  obtain ⟨B, hB⟩ := hm.1
  exact ha.clm_apply_of_forall hm.2 hB

/-- Almost-everywhere equal symbols have the same boundedness and measurability properties. -/
theorem IsFourierSymbol.congr (hm : IsFourierSymbol m) (hmn : m =ᵐ[volume] n) :
    IsFourierSymbol n := by
  refine ⟨?_, fun x ↦ (hm.2 x).congr (hmn.mono fun ξ hξ ↦ congrArg (fun T ↦ T x) hξ)⟩
  obtain ⟨B, hB⟩ := hm.1
  exact ⟨B, hB.congr (hmn.mono fun ξ hξ ↦ by rw [hξ])⟩

/-- Every constant operator field is a Fourier symbol. -/
@[simp]
theorem _root_.ContinuousLinearMap.isFourierSymbol_const (A : X →L[ℂ] Y) :
    IsFourierSymbol (fun _ : V ↦ A) :=
  ⟨⟨‖A‖, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩, fun _ ↦ aestronglyMeasurable_const⟩

/-- Sums of Fourier symbols are Fourier symbols. -/
theorem IsFourierSymbol.add (hm : IsFourierSymbol m) (hn : IsFourierSymbol n) :
    IsFourierSymbol (m + n) := by
  obtain ⟨B, hB⟩ := hm.1
  obtain ⟨K, hK⟩ := hn.1
  refine ⟨⟨B + K, ?_⟩, fun x ↦ (hm.2 x).add (hn.2 x)⟩
  filter_upwards [hB, hK] with ξ hξ hξ'
  exact (norm_add_le _ _).trans (add_le_add hξ hξ')

/-- Scalar multiples of Fourier symbols are Fourier symbols. -/
theorem IsFourierSymbol.smul (hm : IsFourierSymbol m) (c : ℂ) :
    IsFourierSymbol (c • m) := by
  obtain ⟨B, hB⟩ := hm.1
  refine ⟨⟨‖c‖ * B, ?_⟩, fun x ↦ (hm.2 x).const_smul c⟩
  filter_upwards [hB] with ξ hξ
  simpa only [Pi.smul_apply, norm_smul] using mul_le_mul_of_nonneg_left hξ (norm_nonneg c)

/-- Composable Fourier symbols are closed under pointwise composition. -/
theorem IsFourierSymbol.comp {n : V → Y →L[ℂ] Z} (hn : IsFourierSymbol n)
    (hm : IsFourierSymbol m) : IsFourierSymbol (fun ξ ↦ (n ξ).comp (m ξ)) := by
  obtain ⟨B, hB⟩ := hm.1
  obtain ⟨K, hK⟩ := hn.1
  refine ⟨⟨max K 0 * max B 0, ?_⟩, fun x ↦
    (hm.2 x).clm_apply_of_forall hn.2⟩
  filter_upwards [hB, hK] with ξ hξ hξ'
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hξ'.trans (le_max_left _ _)) (hξ.trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))

/-- A Fourier multiplier estimate on the full inverse Fourier image of integrable data.
The output is required to belong to `Lᵖ` as well as satisfy the estimate. -/
def FourierMultiplierBound (p : ℝ≥0∞) (m : V → X →L[ℂ] Y) (C : ℝ≥0) : Prop :=
  IsFourierSymbol m ∧ ∀ a : V → X, Integrable a → MemLp (𝓕⁻ a) p volume →
    MemLp (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ∧
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume

/-- Characterization by integrable Fourier data and their inverse transforms. Integrability
of the multiplied datum follows from the symbol condition. -/
theorem fourierMultiplierBound_iff : FourierMultiplierBound p m C ↔
    IsFourierSymbol m ∧ ∀ a : V → X, Integrable a → MemLp (𝓕⁻ a) p volume →
      MemLp (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ∧
        eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume := (Iff.rfl)

/-- A multiplier bound includes the boundedness and measurability of its symbol. -/
theorem FourierMultiplierBound.isFourierSymbol (h : FourierMultiplierBound p m C) :
    IsFourierSymbol m := h.1

/-- Applying the multiplier estimate to an integrable frequency datum. -/
theorem FourierMultiplierBound.apply (h : FourierMultiplierBound p m C) {a : V → X}
    (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
    MemLp (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ∧
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume :=
  h.2 a ha hap

/-- Enlarging the constant preserves a multiplier bound. -/
theorem FourierMultiplierBound.mono (h : FourierMultiplierBound p m C) (hCD : C ≤ D) :
    FourierMultiplierBound p m D := by
  refine ⟨h.1, fun a ha hap ↦ ?_⟩
  obtain ⟨hmp, hle⟩ := h.apply ha hap
  exact ⟨hmp, hle.trans (by gcongr)⟩

/-- Multiplier bounds are unchanged by almost-everywhere changes to the symbol. -/
theorem FourierMultiplierBound.congr (h : FourierMultiplierBound p m C)
    (hmn : m =ᵐ[volume] n) : FourierMultiplierBound p n C := by
  refine ⟨h.1.congr hmn, fun a ha hap ↦ ?_⟩
  have heq : 𝓕⁻ (fun ξ ↦ m ξ (a ξ)) = 𝓕⁻ (fun ξ ↦ n ξ (a ξ)) :=
    funext (Real.fourierInv_congr_ae (hmn.mono fun ξ hξ ↦ congrArg (fun T ↦ T (a ξ)) hξ))
  simpa only [heq] using h.apply ha hap

/-- The sum rule for Fourier multiplier estimates. -/
theorem FourierMultiplierBound.add (hm : FourierMultiplierBound p m C)
    (hn : FourierMultiplierBound p n D) (hp : 1 ≤ p) :
    FourierMultiplierBound p (m + n) (C + D) := by
  refine ⟨hm.1.add hn.1, fun a ha hap ↦ ?_⟩
  obtain ⟨hmp, hmle⟩ := hm.apply ha hap
  obtain ⟨hnp, hnle⟩ := hn.apply ha hap
  have heq : 𝓕⁻ (fun ξ ↦ (m + n) ξ (a ξ)) =
      𝓕⁻ (fun ξ ↦ m ξ (a ξ)) + 𝓕⁻ (fun ξ ↦ n ξ (a ξ)) :=
    (hm.1.integrable_apply ha).fourierInv_add (hn.1.integrable_apply ha)
  rw [heq]
  exact ⟨hmp.add hnp, (eLpNorm_add_le hp).trans
    (by simpa only [ENNReal.coe_add, add_mul] using add_le_add hmle hnle)⟩

/-- The product rule for composable Fourier multipliers. -/
theorem FourierMultiplierBound.comp {n : V → Y →L[ℂ] Z}
    (hn : FourierMultiplierBound p n D) (hm : FourierMultiplierBound p m C) :
    FourierMultiplierBound p (fun ξ ↦ (n ξ).comp (m ξ)) (D * C) := by
  refine ⟨hn.1.comp hm.1, fun a ha hap ↦ ?_⟩
  obtain ⟨hmp, hmle⟩ := hm.apply ha hap
  obtain ⟨hnp, hnle⟩ := hn.apply (hm.1.integrable_apply ha) hmp
  refine ⟨hnp, hnle.trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr

/-- A constant symbol acts fibrewise, with bound its operator norm. -/
theorem _root_.ContinuousLinearMap.fourierMultiplierBound_const
    [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] Y) : FourierMultiplierBound p (fun _ : V ↦ A) ‖A‖₊ := by
  refine ⟨A.isFourierSymbol_const, fun a ha hap ↦ ?_⟩
  have heq : 𝓕⁻ (fun ξ ↦ A (a ξ)) = fun x ↦ A (𝓕⁻ a x) := funext (A.fourierInv_comp ha)
  rw [heq]
  exact ⟨A.comp_memLp' hap, by
    simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (A.continuous.comp_aestronglyMeasurable hap.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ A.le_opNorm (𝓕⁻ a x)) p⟩

/-- Every nonnegative constant bounds the zero multiplier. -/
@[simp]
theorem fourierMultiplierBound_zero : FourierMultiplierBound p (0 : V → X →L[ℂ] Y) C := by
  refine ⟨(0 : X →L[ℂ] Y).isFourierSymbol_const, fun a _ _ ↦ ?_⟩
  have hz : 𝓕⁻ (fun _ : V ↦ (0 : Y)) = 0 := by
    ext x
    simp [Real.fourierInv_eq]
  simp [hz]

end TauCeti
