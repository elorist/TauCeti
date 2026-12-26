/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.Probability.RandomSums.Norm.EssentialSupremum
import TauCeti.Probability.RandomSums.Norm.Orthogonal

/-!
# No moment multiplier into the essential supremum

For independent real signs or uniform complex phases, any two positive finite moments of a random
sum are comparable, uniformly over the number of summands. The essential supremum is different: a
sum of `n` such coefficients has essential supremum `n` and second moment norm `√n`, so no
constant bounds the essential supremum by a finite moment, even for scalar sums
(`MeasureTheory.Measure.IsUnitLaw.exists_momentBound_top_iff`). The finiteness of the larger
exponent in the Kahane–Khintchine inequalities is therefore necessary.

For a moment above the second, logarithmic convexity of the `Lᵖ` norms first turns a comparison
of the essential supremum with that moment into one with the second moment.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2, pp. 12–22.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- For a unit law on `ℝ` or `ℂ` and a nonzero normed space, some finite multiplier bounds the
essential supremum of every finite random sum by its `p`-th moment norm only in the trivial case
`p = ∞`. -/
theorem IsUnitLaw.exists_momentBound_top_iff {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] {ν : Measure 𝕜}
    [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {p : ℝ≥0∞} :
    (∃ K : ℝ≥0, TauCeti.MomentBound ν E ∞ p K) ↔ p = ∞ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK⟩
    by_contra hp
    let s := max p 2
    have hs : s ≠ ∞ := (max_lt (lt_top_iff_ne_top.2 hp) ENNReal.ofNat_lt_top).ne
    let L : ℝ≥0∞ := K ^ ((2⁻¹ : ℝ≥0∞).toReal / s⁻¹.toReal)
    -- Compare the two norms of a sum of `n` unit coefficients.
    have h (n : ℕ) : (n : ℝ≥0∞) ≤ L * ENNReal.ofReal √n := by
      have h₁ : ν.lawNorm ∞ (fun _ : Fin n ↦ (1 : 𝕜)) ≤
          K * ν.lawNorm s (fun _ : Fin n ↦ (1 : 𝕜)) := by
        have h₀ := TauCeti.momentBound_iff.1 hK.scalar n fun _ ↦ 1
        rw [← lawNorm_def, ← lawNorm_def] at h₀
        exact h₀.trans (by gcongr; exact lawNorm_mono_exponent (le_max_left _ _) _)
      have h₂ := eLpNorm_le_rpow_mul_eLpNorm_of_eLpNorm_le_mul (p := 2) (q := ∞) (s := s) (r := ∞)
        two_ne_zero (le_max_right _ _) (lt_top_iff_ne_top.2 hs) le_top le_rfl
        (by simpa only [lawNorm_def] using
          (hν.memLp_id ∞).lawNorm_ne_top (fun _ : Fin n ↦ (1 : 𝕜)))
        (by simpa only [lawNorm_def] using h₁)
      rw [← lawNorm_def, ← lawNorm_def, hν.lawNorm_top_eq_sum_eNorm,
        lawNorm_two_eq_ofReal_sqrt hν.integral_id hν.integral_norm_sq] at h₂
      simpa [L] using h₂
    -- For `n = m ^ 2` with `m > L` this is impossible.
    have hL : L ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hL
    have hm₀ : (m : ℝ≥0∞) ≠ 0 := (zero_le.trans_lt hm).ne'
    have hle := h (m ^ 2)
    rw [Nat.cast_pow, Nat.cast_pow, Real.sqrt_sq m.cast_nonneg, ENNReal.ofReal_natCast, sq] at hle
    exact hm.not_ge ((ENNReal.mul_le_mul_iff_left hm₀ (ENNReal.natCast_ne_top m)).1 hle)
  · rintro rfl
    exact ⟨1, TauCeti.momentBound_iff.2 fun n x ↦ by simp⟩

end MeasureTheory.Measure
