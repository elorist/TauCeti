/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Kwapien
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.GaussianBall

/-!
# Hilbert spaces and R-bounds of the operator ball

Every uniformly bounded family of operators on a Hilbert space is R-bounded, with the same
constant. Conversely, if the closed unit ball of the bounded operators on a Banach space `X` is
R-bounded, then `X` is isomorphic to a Hilbert space.

The closed unit ball of the operators from `X` to `Y` has finite family bound at the second
moments exactly when `X` has cotype two and `Y` has type two
(`TauCeti.RBounded.familyBound_closedBall_two_lt_top_iff`), because every uniformly bounded family
is contained in a multiple of the ball. For `Y = X`, Kwapień's theorem turns this into the
characterization of Hilbert spaces, for signs or phases
(`TauCeti.RBounded.unit_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv`) and for
standard Gaussian coefficients
(`TauCeti.RBounded.gaussian_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv`).
In the Gaussian case the distortion `‖e‖ ‖e⁻¹‖` of the isomorphism `e` is at most the family bound
of the ball (`TauCeti.RBounded.exists_hilbert_equiv_of_gaussian_familyBound_closedBall`).

## References

* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972), 583–595.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6, pp. 234–237.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise

universe u

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ν : Measure 𝕜}

/-- **R-boundedness of the operator ball.** For a centered coefficient law with finite nonzero
second moment and nonzero spaces, the closed unit ball of the bounded operators from `X` to `Y`
has finite family bound at the second moments exactly when `X` has cotype two and `Y` has type
two. -/
theorem familyBound_closedBall_two_lt_top_iff [IsProbabilityMeasure ν] [Nontrivial X] [Nontrivial Y]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] Y) 1) < ∞ ↔
      TypeCotype.cot X ν 2 2 < ∞ ∧ TypeCotype.tau Y ν 2 2 < ∞ := by
  rw [← forall_familyBound_two_lt_top_iff hν h0 hσ]
  refine ⟨fun h S hS ↦ ?_, fun h ↦ h _ ?_⟩
  · -- Scale the family into the unit ball.
    set M := (⨆ T ∈ S, ‖T‖ₑ).toReal
    have hsub : S ⊆ ((M + 1 : ℝ) : 𝕜) • Metric.closedBall (0 : X →L[𝕜] Y) 1 := by
      have : 0 ≤ M := ENNReal.toReal_nonneg
      rw [smul_closedBall' (by exact_mod_cast (by positivity : M + 1 ≠ 0)), smul_zero, mul_one,
        RCLike.norm_ofReal, abs_of_pos (by positivity)]
      refine fun T hT ↦ mem_closedBall_zero_iff.2 ?_
      have h : ‖T‖ₑ ≤ ⨆ T ∈ S, ‖T‖ₑ := le_iSup₂ (f := fun (T : X →L[𝕜] Y) (_ : T ∈ S) ↦ ‖T‖ₑ) T hT
      have h' := ENNReal.toReal_mono hS.ne h
      rw [toReal_eNorm] at h'
      linarith
    refine (familyBound_mono hsub).trans_lt ?_
    rw [familyBound_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top h
  · refine lt_of_le_of_lt (iSup₂_le fun T hT ↦ ?_) ENNReal.one_lt_top
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact mem_closedBall_zero_iff.1 hT

/-- The unit ball of the operators on `X` has finite family bound exactly when `X` has type two
and cotype two, including the zero space. -/
private theorem familyBound_closedBall_self_lt_top_iff [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) (hσ : eLpNorm id 2 ν ≠ 0) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) < ∞ ↔
      TypeCotype.tau X ν 2 2 ≠ ∞ ∧ TypeCotype.cot X ν 2 2 ≠ ∞ := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have h : familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) = 0 := by
      refine nonpos_iff_eq_zero.1 ((familyBound_le_tau_mul_cot (r := 2)).trans ?_)
      simp
    simp [h]
  · rw [familyBound_closedBall_two_lt_top_iff hν h0 hσ, and_comm, lt_top_iff_ne_top,
      lt_top_iff_ne_top]

/-- **Hilbert spaces through R-bounded operator balls.** For sign or phase coefficients, the
closed unit ball of the bounded operators on a Banach space `X` is R-bounded if and only if `X` is
isomorphic to a Hilbert space. -/
theorem unit_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv [CompleteSpace X]
    [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) < ∞ ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  rw [familyBound_closedBall_self_lt_top_iff (hν.memLp_id 2) hν.integral_id
    (by simp [hν.eLpNorm_id two_ne_zero])]
  exact TypeCotype.unit_type_two_and_cotype_two_iff_exists_hilbert_equiv hν

/-- **Hilbert spaces through Gaussian-bounded operator balls.** For standard Gaussian
coefficients, the closed unit ball of the bounded operators on a Banach space `X` has finite
family bound if and only if `X` is isomorphic to a Hilbert space. -/
theorem gaussian_familyBound_closedBall_lt_top_iff_exists_hilbert_equiv
    [CompleteSpace X] (hν : IsStandardGaussianLaw ν) :
    familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) < ∞ ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  have := hν.isProbabilityMeasure
  rw [familyBound_closedBall_self_lt_top_iff (hν.memLp_id ENNReal.ofNat_ne_top) hν.integral_id
    (by simp [hν.eLpNorm_id_two])]
  exact TypeCotype.gaussian_type_two_and_cotype_two_iff_exists_hilbert_equiv hν

/-- **Kwapień's isomorphism with the constant of the operator ball.** If the closed unit ball of
the bounded operators on a Banach space `X` has finite Gaussian family bound `C`, then `X` is
isomorphic to a Hilbert space with distortion `‖e‖ ‖e⁻¹‖` at most `C`. -/
theorem exists_hilbert_equiv_of_gaussian_familyBound_closedBall [CompleteSpace X]
    (hν : IsStandardGaussianLaw ν)
    (h : familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) ≠ ∞) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H) (e : X ≃L[𝕜] H),
      ‖e.toContinuousLinearMap‖ₑ * ‖e.symm.toContinuousLinearMap‖ₑ ≤
        familyBound ν 2 2 (Metric.closedBall (0 : X →L[𝕜] X) 1) := by
  have := hν.isProbabilityMeasure
  obtain ⟨hτ, hc⟩ := (familyBound_closedBall_self_lt_top_iff (hν.memLp_id ENNReal.ofNat_ne_top)
    hν.integral_id (by simp [hν.eLpNorm_id_two])).1 h.lt_top
  rw [familyBound_closedBall hν]
  exact TypeCotype.exists_hilbert_equiv_of_gaussian_type_two_of_cotype_two hν hτ hc

end TauCeti.RBounded
