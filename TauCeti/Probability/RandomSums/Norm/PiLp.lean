/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Probability.RandomSums.Norm
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Random sums along an isometric copy of `ℓʳₙ`

If `n ≠ 0` vectors `y i` of a seminormed space span `ℓʳₙ` isometrically, that is,
`‖∑ i, c i • y i‖` is the `ℓʳ` norm of `c` for every scalar tuple `c`, then the random sum with
independent coefficients of law `ν` has `r`-th moment `n ^ (1 / r)` times the scalar `r`-th
moment of `ν` (`MeasureTheory.Measure.lawNorm_eq_of_norm_sum_smul_eq`): the `ℓʳ` sum and the
`Lʳ` seminorm can be interchanged, and every coordinate has the law `ν`.

If the `ℓʳ` norm is only an upper bound, `‖∑ i, c i • y i‖ ≤ ‖c‖_{ℓʳ}`, and `ν` has a finite
moment of order `s < r`, then the `s`-th random norms are `o(n ^ (1 / s))`, uniformly over all
such tuples (`MeasureTheory.MemLp.exists_lawNorm_le_of_norm_sum_smul_le`). No higher moment of `ν`
is needed: the large coefficients are truncated.

For a finite family indexed by a sigma type, all rows sharing one family of independent
coefficients, Minkowski's inequality for mixed norms compares the `ℓᵖ` norm of the `r`-th row
moments with the `Lʳ` seminorm of the `ℓᵖ` tuple of row sums: the former is the larger one when
`p ≤ r` (`MeasureTheory.Measure.eLpNorm_toLp_sum_le_eLpNorm_count_lawNorm`) and the smaller one
when `r ≤ p` (`MeasureTheory.Measure.eLpNorm_count_lawNorm_le_eLpNorm_toLp_sum`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ}

omit [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] in
/-- The `Lʳ` seminorm of the `ℓʳₙ` norm of a function of independent coordinates of law `ν`,
applied coordinatewise. -/
private theorem eLpNorm_toLp_comp_pi {f : 𝕜 → 𝕜} (hf : AEStronglyMeasurable f ν) (hn : n ≠ 0) :
    eLpNorm (fun z : Fin n → 𝕜 ↦ WithLp.toLp r fun i ↦ f (z i)) r (Measure.pi fun _ ↦ ν) =
      eLpNorm f r ν * (n : ℝ≥0∞) ^ r.toReal⁻¹ := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hcoord (i : Fin n) : eLpNorm (fun z : Fin n → 𝕜 ↦ f (z i)) r (Measure.pi fun _ ↦ ν) =
      eLpNorm f r ν :=
    eLpNorm_comp_measurePreserving hf (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← eLpNorm_count_eLpNorm_eval_piLp]
  simp only [hcoord]
  rw [eLpNorm_const _ hr₀ (NeZero.ne _), Measure.count_univ, one_div]
  simp

/-- A tuple of `n ≠ 0` vectors spanning `ℓʳₙ` isometrically has random norm `n ^ (1 / r)` times
the scalar `r`-th moment at moment `r`. -/
theorem lawNorm_eq_of_norm_sum_smul_eq {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) :
    lawNorm ν r y = eLpNorm id r ν * (n : ℝ≥0∞) ^ r.toReal⁻¹ := by
  rw [← eLpNorm_toLp_comp_pi measurable_id.aestronglyMeasurable hn, lawNorm_def]
  exact eLpNorm_congr_eNorm_ae
    (by fun_prop : Continuous fun z : Fin n → 𝕜 ↦ ∑ i, z i • y i).aestronglyMeasurable
    (PiLp.continuous_toLp r _).aestronglyMeasurable
    (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.mpr (hy z))

omit [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] in
/-- The `ℓʳₙ` norm of a bounded function applied coordinatewise. -/
private theorem eNorm_toLp_comp_le {f : 𝕜 → 𝕜} {M : ℝ≥0} (hM : ∀ z, ‖f z‖₊ ≤ M) (hn : n ≠ 0)
    (z : Fin n → 𝕜) :
    ‖WithLp.toLp r fun i ↦ f (z i)‖ₑ ≤ M * (n : ℝ≥0∞) ^ r.toReal⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hconst : ‖WithLp.toLp r (Function.const (Fin n) (M : ℝ))‖ₑ =
      M * (n : ℝ≥0∞) ^ r.toReal⁻¹ := by
    rw [eNorm_eq_nnNorm, PiLp.nnNorm_toLp_const', Fintype.card_fin, one_div, ENNReal.toReal_inv,
      mul_comm, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_natCast]
    simp
  rw [← hconst, eNorm_le_iff_norm_le]
  exact PiLp.norm_mono fun i ↦ by simpa using NNReal.coe_le_coe.2 (hM (z i))

/-- **Random sums of vectors dominated by `ℓʳₙ`.** Let `1 ≤ s ≤ r` and let `ν` have a finite
`s`-th moment. For every `ε ≠ 0` there is a finite `K` such that any `n` vectors `y i` with
`‖∑ i, c i • y i‖ ≤ ‖c‖_{ℓʳ}` for all scalar tuples `c` have `s`-th random norm at most
`K * n ^ (1 / r) + ε * n ^ (1 / s)`. In particular, for `s < r` these random norms are
`o(n ^ (1 / s))`, even when `ν` has no finite moment beyond the `s`-th. -/
theorem _root_.MeasureTheory.MemLp.exists_lawNorm_le_of_norm_sum_smul_le {s : ℝ≥0∞}
    [Fact (1 ≤ s)] (hν : MemLp id s ν) (hsr : s ≤ r) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (y : Fin n → F),
      (∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ ≤ ‖WithLp.toLp r c‖) →
        lawNorm ν s y ≤ K * (n : ℝ≥0∞) ^ r.toReal⁻¹ + ε * (n : ℝ≥0∞) ^ s.toReal⁻¹ := by
  have hs₀ : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  obtain ⟨M, -, hM⟩ := hν.eLpNorm_indicator_norm_ge_pos_le (pos_iff_ne_zero.2 hε)
  refine ⟨M.toNNReal, fun n y hy ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [lawNorm_def]; simp
  -- Split the coefficients according to whether their norm is at least `M`.
  set B : Set 𝕜 := {z | M ≤ ‖z‖₊}
  have hB : MeasurableSet B := measurableSet_le measurable_const measurable_nnNorm.coe_nnreal_real
  have hu : StronglyMeasurable (B.indicator id : 𝕜 → 𝕜) :=
    measurable_id.stronglyMeasurable.indicator hB
  have hw : StronglyMeasurable (Bᶜ.indicator id : 𝕜 → 𝕜) :=
    measurable_id.stronglyMeasurable.indicator hB.compl
  have hmeas {f : 𝕜 → 𝕜} (hf : StronglyMeasurable f) :
      AEStronglyMeasurable (fun z : Fin n → 𝕜 ↦ ∑ i, f (z i) • y i) (Measure.pi fun _ ↦ ν) :=
    (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (hf.comp_measurable (measurable_pi_apply i)).smul_const (y i)).aestronglyMeasurable
  have hsplit : (fun z : Fin n → 𝕜 ↦ ∑ i, z i • y i) =
      (fun z ↦ ∑ i, Bᶜ.indicator id (z i) • y i) + fun z ↦ ∑ i, B.indicator id (z i) • y i := by
    funext z
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Set.indicator_compl_add_self_apply, id]
  rw [lawNorm_def, hsplit]
  refine (eLpNorm_add_le (Fact.out : 1 ≤ s)).trans (add_le_add ?_ ?_)
  · -- The small coefficients contribute at most the `ℓʳ` norm of a constant tuple.
    have hw' (z : 𝕜) : ‖Bᶜ.indicator id z‖₊ ≤ M.toNNReal := by
      by_cases hz : z ∈ B
      · simp [hz]
      · simpa [hz] using NNReal.le_toNNReal_of_coe_le (not_le.1 hz).le
    refine (eLpNorm_le_of_ae_eNorm_bound (hmeas hw) (.of_forall fun z ↦
      (eNorm_le_iff_norm_le.2 (hy fun i ↦ Bᶜ.indicator id (z i))).trans
        (eNorm_toLp_comp_le hw' hn z))).trans_eq ?_
    simp
  · -- The large coefficients are small in `Lˢ`, and the `ℓʳ` norm is at most the `ℓˢ` norm.
    refine (eLpNorm_mono_eNorm (hmeas hu) fun z ↦ eNorm_le_iff_norm_le.2 <|
      (hy fun i ↦ B.indicator id (z i)).trans <| PiLp.norm_toLp_ofLp_le_of_le
        (WithLp.toLp s fun i ↦ B.indicator id (z i)) hs₀ hsr).trans ?_
    rw [eLpNorm_toLp_comp_pi hu.aestronglyMeasurable hn]
    exact mul_le_mul_left hM _

section Rows

variable {ι E : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [Fact (1 ≤ r)] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The `r`-th moment of one row of a family indexed by a sigma type is the `Lʳ` seminorm of its
random row sum with the coefficients of the whole family. -/
private theorem lawNorm_row_eq (x : Sigma κ → E) (i : ι) :
    lawNorm ν r (fun j ↦ x ⟨i, j⟩) = eLpNorm (fun z : Sigma κ → 𝕜 ↦
      ‖∑ j, z ⟨i, j⟩ • x ⟨i, j⟩‖ₑ) r (Measure.pi fun _ ↦ ν) := by
  rw [lawNorm_def, eLpNorm_eNorm _ (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
    ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩).aestronglyMeasurable]
  exact (eLpNorm_comp_measurePreserving
    (by fun_prop : Continuous fun z : κ i → 𝕜 ↦ ∑ j, z j • x ⟨i, j⟩).aestronglyMeasurable
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Sigma κ ↦ ν)
      ⟨Sigma.mk i, sigma_mk_injective⟩)).symm

omit [Fact (1 ≤ r)] in
/-- For `1 ≤ p ≤ r`, the `Lʳ` seminorm of the `ℓᵖ` tuple of the random row sums of a finite
family indexed by a sigma type, all rows sharing one family of independent coefficients, is at
most the `ℓᵖ` norm of its `r`-th row moments. The bound includes infinite values, `r = ∞` and
empty rows. -/
theorem eLpNorm_toLp_sum_le_eLpNorm_count_lawNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpr : p ≤ r)
    (x : Sigma κ → E) :
    eLpNorm (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) r
        (Measure.pi fun _ ↦ ν) ≤
      eLpNorm (fun i ↦ lawNorm ν r (fun j ↦ x ⟨i, j⟩)) p Measure.count := by
  have h := TauCeti.eLpNorm_eLpNorm_swap_le (μ := Measure.count)
    (ν := Measure.pi fun _ : Sigma κ ↦ ν) (measurable_from_prod_countable_right
      (f := fun w : ι × (Sigma κ → 𝕜) ↦ ‖∑ j, w.2 ⟨w.1, j⟩ • x ⟨w.1, j⟩‖ₑ) fun i ↦
        (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
          ‖∑ j, z ⟨i, j⟩ • x ⟨i, j⟩‖ₑ).measurable).aestronglyMeasurable hpr
  have hcount (f : ι → E) : eLpNorm (fun i ↦ ‖f i‖ₑ) p Measure.count = ‖WithLp.toLp p f‖ₑ := by
    rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp]
  simp only [hcount, ← lawNorm_row_eq] at h
  rwa [← eLpNorm_eNorm _ (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
    WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)).aestronglyMeasurable]

omit [Fact (1 ≤ r)] in
/-- For `r ≤ q` with `1 ≤ q`, the `ℓ^q` norm of the `r`-th row moments of a finite family indexed
by a sigma type is at most the `Lʳ` seminorm of the `ℓ^q` tuple of its random row sums, all rows
sharing one family of independent coefficients. The bound includes infinite values, `q = ∞` and
empty rows. -/
theorem eLpNorm_count_lawNorm_le_eLpNorm_toLp_sum {q : ℝ≥0∞} [Fact (1 ≤ q)] (hrq : r ≤ q)
    (x : Sigma κ → E) :
    eLpNorm (fun i ↦ lawNorm ν r (fun j ↦ x ⟨i, j⟩)) q Measure.count ≤
      eLpNorm (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp q (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) r
        (Measure.pi fun _ ↦ ν) := by
  have h := TauCeti.eLpNorm_eLpNorm_swap_le (μ := Measure.pi fun _ : Sigma κ ↦ ν)
    (ν := Measure.count) (measurable_from_prod_countable_left
      (f := fun w : (Sigma κ → 𝕜) × ι ↦ ‖∑ j, w.1 ⟨w.2, j⟩ • x ⟨w.2, j⟩‖ₑ) fun i ↦
        (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
          ‖∑ j, z ⟨i, j⟩ • x ⟨i, j⟩‖ₑ).measurable).aestronglyMeasurable hrq
  have hcount (f : ι → E) : eLpNorm (fun i ↦ ‖f i‖ₑ) q Measure.count = ‖WithLp.toLp q f‖ₑ := by
    rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp]
  simp only [hcount, ← lawNorm_row_eq] at h
  rwa [← eLpNorm_eNorm _ (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
    WithLp.toLp q (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)).aestronglyMeasurable]

end Rows

end MeasureTheory.Measure
