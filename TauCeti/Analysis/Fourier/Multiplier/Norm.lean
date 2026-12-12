/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic

/-!
# Optimal Fourier multiplier bounds

The extended multiplier norm is the infimum of all finite bounds on the inverse Fourier
`L¹` core. It is infinite when no bound exists. Every finite upper bound on this infimum
is itself admissible. This gives the norm rules for sums and composable products without
assuming that either fibre is Hilbert or reflexive. The infimum-attainment argument follows
`TauCeti.UMD.cubeBound_iff_beta_le`, using finiteness of the input norm of each core test.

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

/-- The optimal Fourier multiplier bound, with value infinity when there is no finite bound. -/
def fourierMultiplierNorm (p : ℝ≥0∞) (m : V → X →L[ℂ] Y) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // FourierMultiplierBound p m C}, (C.val : ℝ≥0∞)

variable {p : ℝ≥0∞} {m n : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- The infimum characterization of the multiplier norm. -/
theorem fourierMultiplierNorm_def : fourierMultiplierNorm p m =
    ⨅ C : {C : ℝ≥0 // FourierMultiplierBound p m C}, (C.val : ℝ≥0∞) := (rfl)

/-- An admissible bound bounds the optimal multiplier norm. -/
theorem FourierMultiplierBound.norm_le (h : FourierMultiplierBound p m C) :
    fourierMultiplierNorm p m ≤ C :=
  iInf_le_of_le ⟨C, h⟩ le_rfl

/-- A lower bound on the multiplier norm can be checked on all admissible constants. -/
theorem le_fourierMultiplierNorm_iff {b : ℝ≥0∞} : b ≤ fourierMultiplierNorm p m ↔
    ∀ C : ℝ≥0, FourierMultiplierBound p m C → b ≤ C := by
  simp only [fourierMultiplierNorm_def, le_iInf_iff, Subtype.forall]

/-- A finite constant bounds the multiplier norm exactly when it is admissible. In particular,
a finite optimal multiplier norm is attained. -/
theorem fourierMultiplierBound_iff_norm_le : FourierMultiplierBound p m C ↔
    fourierMultiplierNorm p m ≤ C := by
  refine ⟨FourierMultiplierBound.norm_le, fun h ↦ ?_⟩
  obtain ⟨D, _⟩ := iInf_lt_iff.mp (h.trans_lt ENNReal.coe_lt_top :
    (⨅ D : {D : ℝ≥0 // FourierMultiplierBound p m D}, (D.val : ℝ≥0∞)) < ∞)
  have : Nonempty {D : ℝ≥0 // FourierMultiplierBound p m D} := ⟨D⟩
  refine fourierMultiplierBound_iff.2
    ⟨D.property.isFourierSymbol, fun a ha hap ↦ ⟨(D.property.apply ha hap).1, ?_⟩⟩
  calc
    _ ≤ fourierMultiplierNorm p m * eLpNorm (𝓕⁻ a) p volume := by
      rw [fourierMultiplierNorm_def, ENNReal.iInf_mul (by simp [hap.eLpNorm_ne_top])]
      exact le_iInf fun K ↦ (K.property.apply ha hap).2
    _ ≤ C * eLpNorm (𝓕⁻ a) p volume := by gcongr

/-- The nonnegative real value of a finite multiplier norm is an admissible bound. -/
theorem fourierMultiplierBound_norm_toNNReal (h : fourierMultiplierNorm p m ≠ ∞) :
    FourierMultiplierBound p m (fourierMultiplierNorm p m).toNNReal := by
  rw [fourierMultiplierBound_iff_norm_le, ENNReal.coe_toNNReal h]

/-- Finiteness of the multiplier norm is equivalent to existence of a finite bound. -/
theorem fourierMultiplierNorm_ne_top_iff : fourierMultiplierNorm p m ≠ ∞ ↔
    ∃ C : ℝ≥0, FourierMultiplierBound p m C :=
  ⟨fun h ↦ ⟨_, fourierMultiplierBound_norm_toNNReal h⟩,
    fun ⟨_, h⟩ ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top h.norm_le⟩

/-- Almost-everywhere equal symbols have equal multiplier norms. -/
theorem fourierMultiplierNorm_congr (hmn : m =ᵐ[volume] n) :
    fourierMultiplierNorm p m = fourierMultiplierNorm p n := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.2 fun C h ↦ (h.congr hmn.symm).norm_le
  · exact le_fourierMultiplierNorm_iff.2 fun C h ↦ (h.congr hmn).norm_le

/-- The zero multiplier has norm zero at every exponent. -/
@[simp]
theorem fourierMultiplierNorm_zero : fourierMultiplierNorm p (0 : V → X →L[ℂ] Y) = 0 :=
  le_antisymm fourierMultiplierBound_zero.norm_le zero_le

/-- A constant symbol has multiplier norm at most its operator norm. -/
theorem _root_.ContinuousLinearMap.fourierMultiplierNorm_const_le
    [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] Y) : fourierMultiplierNorm p (fun _ : V ↦ A) ≤ ‖A‖₊ :=
  A.fourierMultiplierBound_const.norm_le

/-- Subadditivity of the Fourier multiplier norm for `1 ≤ p`, including the infinite exponent. -/
theorem fourierMultiplierNorm_add (hp : 1 ≤ p) (m n : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (m + n) ≤ fourierMultiplierNorm p m + fourierMultiplierNorm p n := by
  by_cases hm : fourierMultiplierNorm p m = ∞
  · simp [hm]
  by_cases hn : fourierMultiplierNorm p n = ∞
  · simp [hn]
  have h := ((fourierMultiplierBound_norm_toNNReal hm).add
    (fourierMultiplierBound_norm_toNNReal hn) hp).norm_le
  simpa only [ENNReal.coe_add, ENNReal.coe_toNNReal hm, ENNReal.coe_toNNReal hn] using h

/-- Submultiplicativity for composable symbols with finite multiplier norms. No restriction on
the exponent is needed for the composition rule. -/
theorem fourierMultiplierNorm_comp (m : V → X →L[ℂ] Y) (n : V → Y →L[ℂ] Z)
    (hm : fourierMultiplierNorm p m ≠ ∞) (hn : fourierMultiplierNorm p n ≠ ∞) :
    fourierMultiplierNorm p (fun ξ ↦ (n ξ).comp (m ξ)) ≤
      fourierMultiplierNorm p n * fourierMultiplierNorm p m := by
  have h := ((fourierMultiplierBound_norm_toNNReal hn).comp
    (fourierMultiplierBound_norm_toNNReal hm)).norm_le
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal hn, ENNReal.coe_toNNReal hm] using h

end TauCeti
