/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Dense synthesis in Bochner spaces

If finite sums of the images of a family of operators are dense in the target,
the same holds for the induced operators on Bochner spaces at every finite
exponent. This allows one to extend maps on finite sums to all functions with
values in the closed span, even when the family is linearly dependent.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {ι 𝕜 E F T : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [MeasurableSpace T] {μ : Measure T} {s : ℝ≥0∞} [Fact (1 ≤ s)]

/-- If finite sums of vectors of the form `L i x` are dense in `F`, then finite sums of
postcompositions by the `L i` are dense in `Lˢ(μ; F)` for `1 ≤ s < ∞`. -/
theorem denseRange_lsum_compLpL (L : ι → E →L[𝕜] F)
    (hL : DenseRange (Finsupp.lsum 𝕜 fun i ↦ (L i).toLinearMap)) (hs : s ≠ ∞) :
    DenseRange (Finsupp.lsum 𝕜 fun i ↦ ((L i).compLpL s μ).toLinearMap) := by
  let R := Finsupp.lsum 𝕜 fun i ↦ ((L i).compLpL s μ).toLinearMap
  have hspan : (Submodule.span 𝕜 (Set.range (Finsupp.lsum 𝕜 fun i ↦
      (L i).toLinearMap))).topologicalClosure = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y ↦ ?_
    exact closure_mono (Submodule.subset_span (R := 𝕜)) (hL y)
  have htop : R.range.topologicalClosure = ⊤ := by
    refine Lp.eq_top_of_forall_indicatorConstLp_mem hs hspan
      (Submodule.isClosed_topologicalClosure _) ?_
    rintro A hA hμA _ ⟨b, rfl⟩
    rw [← TauCeti.indicatorConstLpL_apply (𝕜 := 𝕜), Finsupp.lsum_apply, Finsupp.sum, map_sum]
    refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    exact ⟨Finsupp.single i (indicatorConstLp s hA hμA (b i)), by
      simp [R, compLp_indicatorConstLp]⟩
  intro f
  rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe, htop]
  exact Submodule.mem_top

end ContinuousLinearMap
