/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.Probability.Martingale.BinaryModel
public import TauCeti.Probability.Martingale.OnCover
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Probability.Martingale.OnCover.DyadicApproximation

/-!
# Paley–Walsh approximation of martingales on a cover

On a nonzero atomless measure space, a martingale on a σ-finite cover with terminal value in `Lᵖ`,
`1 ≤ p < ∞`, is approximated at the times `0, …, n` by a finite binary (Paley–Walsh) martingale
(`TauCeti.BinaryModel`) on a set of positive finite measure, extended by zero
(`TauCeti.MartingaleOnCover.exists_binaryModel_strictMono_eLpNorm_sub_lt`). The approximating
martingale is longer than the given one: `f k` is approximated by the generation `t k`, where
`t 0 < t 1 < ⋯ < t n` and `t n` is the last generation. The errors are measured in `Lᵖ` of the
original measure, and a zero initial value is preserved. An inequality between the values of a
martingale at finitely many times that is stable under such approximation therefore only needs to
be checked for Paley–Walsh martingales.

## Implementation notes

The martingale is first approximated by a martingale `g` on dyadic levels `𝒢 0, …, 𝒢 n` for the
normalized restriction of the measure to a set `s`
(`TauCeti.MartingaleOnCover.exists_dyadic_martingale_restrict_eLpNorm_sub_lt`), and such a
martingale is sampled exactly by a binary model
(`MeasureTheory.Martingale.exists_binaryModel_ae_eq`). The generations found there are only
monotone, since `g` itself need not change from one time to the next. They become strictly
increasing once `g` is sampled together with the martingale `E[1_{A i} | 𝒢 j]`, `i < n`, where
`A i` is a set of `𝒢 (i + 1)` that is not almost everywhere equal to a set of `𝒢 i`: the
coordinate `i` of this martingale differs at the times `i` and `i + 1`. The auxiliary coordinates
are then projected away.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.6 (3.6.1–3.6.7), pp. 244–249.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If the indicator of `A` is almost everywhere its own conditional expectation on `a`, then `A`
is almost everywhere equal to a set of `a`. -/
private theorem measurableSet_eventuallyMeasurableSpace_of_condExp_ae_eq {a : MeasurableSpace Ω}
    {A : Set Ω} (h : μ[A.indicator fun _ ↦ (1 : ℝ) | a] =ᵐ[μ] A.indicator fun _ ↦ 1) :
    MeasurableSet[eventuallyMeasurableSpace a (ae μ)] A := by
  refine ⟨μ[A.indicator fun _ ↦ (1 : ℝ) | a] ⁻¹' {1},
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 1), ?_⟩
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [h] with ω hω
  by_cases hA : ω ∈ A <;> simp [hω, hA]

/-- **Sampling at strictly increasing generations.** A martingale on dyadic levels that increase
strictly, even up to null sets, is sampled by a finite binary model at strictly increasing
generations ending at the last one. A zero initial value is preserved. -/
private theorem exists_binaryModel_strictMono_ae_eq_of_not_le {F : Filtration ℕ m} {f : ℕ → Ω → E}
    (hf : Martingale f F μ) {n : ℕ} (hdy : ∀ j ≤ n, DyadicLevel μ (F j))
    (hstrict : ∀ j < n, ¬ F (j + 1) ≤ eventuallyMeasurableSpace (F j) (ae μ)) :
    ∃ (N : ℕ) (g : ℕ → Ω → E) (t : Fin (n + 1) → ℕ), BinaryModel μ univ N g ∧ StrictMono t ∧
      t (Fin.last n) = N ∧ (∀ j : Fin (n + 1), f j =ᵐ[μ] g (t j)) ∧
      (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) := by
  have := (hdy 0 n.zero_le).isProbabilityMeasure (F.le 0)
  -- For `i < n` choose a set `A i` of level `i + 1` that is new even up to null sets.
  have hA (i : Fin n) : ∃ A, MeasurableSet[F (i + 1)] A ∧
      ¬ MeasurableSet[eventuallyMeasurableSpace (F i) (ae μ)] A := by
    by_contra! h
    exact hstrict i i.isLt h
  choose A hA hA' using hA
  let v : Ω → Fin n → ℝ := fun ω i ↦ (A i).indicator (fun _ ↦ 1) ω
  have hvi (i : Fin n) : Integrable (fun ω ↦ v ω i) μ :=
    (integrable_const 1).indicator (F.le _ _ (hA i))
  have hw : Integrable (fun ω ↦ (f n ω, v ω)) μ := (hf.integrable n).prodMk (.of_eval hvi)
  -- Sample `f` together with the conditional expectations of the indicators of the sets `A i`.
  obtain ⟨N, g, t, hg, ht, htN, hfg, -⟩ :=
    (martingale_condExp (fun ω ↦ (f n ω, v ω)) F μ).exists_binaryModel_ae_eq hdy
  have hfst (j : Fin (n + 1)) : f j =ᵐ[μ] ContinuousLinearMap.fst ℝ E (Fin n → ℝ) ∘ g (t j) := by
    refine (hf.condExp_ae_eq (Nat.lt_succ_iff.1 j.isLt)).symm.trans ?_
    refine (ContinuousLinearMap.comp_condExp_comm hw (.fst ℝ E (Fin n → ℝ))).symm.trans ?_
    exact (hfg j).fun_comp _
  have hsnd (i : Fin n) (j : Fin (n + 1)) :
      μ[(A i).indicator fun _ ↦ (1 : ℝ) | F j] =ᵐ[μ] fun ω ↦ (g (t j) ω).2 i := by
    refine (ContinuousLinearMap.comp_condExp_comm hw
      ((ContinuousLinearMap.proj i).comp (.snd ℝ E (Fin n → ℝ)))).symm.trans ?_
    exact (hfg j).fun_comp _
  refine ⟨N, _, t, hg.continuousLinearMap_comp (.fst ℝ E (Fin n → ℝ)),
    Fin.strictMono_iff_lt_succ.2 fun i ↦ (ht i.castSucc_le_succ).lt_of_ne fun hti ↦ ?_, htN, hfst,
    fun h0 ↦ ?_⟩
  · -- Equal generations at the times `i` and `i + 1` would make `A i` a set of level `i`.
    refine hA' i (measurableSet_eventuallyMeasurableSpace_of_condExp_ae_eq ?_)
    have h := hsnd i i.succ
    rw [← hti] at h
    refine ((hsnd i i.castSucc).trans h.symm).trans (.of_eq ?_)
    exact condExp_of_stronglyMeasurable (F.le _) (stronglyMeasurable_const.indicator (hA i))
      (hvi i)
  · -- The initial generation is the mean of the last one, hence of `f n` and of `f 0`.
    obtain ⟨_, -, -, h⟩ :=
      (hg.continuousLinearMap_comp (.fst ℝ E (Fin n → ℝ))).exists_bit_ae_eq_indicator_setAverage
    refine (h 0 N.zero_le).trans (.of_eq ?_)
    have hlast := hfst (Fin.last n)
    rw [htN, Fin.val_last] at hlast
    have hmean : ∫ ω, f n ω ∂μ = 0 := by
      rw [← integral_condExp (F.le 0),
        integral_congr_ae ((hf.condExp_ae_eq n.zero_le).trans h0), Pi.zero_def, integral_zero]
    funext ω
    simpa [average_eq_integral] using (integral_congr_ae hlast).symm.trans hmean

end TauCeti

namespace TauCeti.MartingaleOnCover

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ m} {f : ℕ → Ω → E}

/-- **Paley–Walsh approximation.** Let `f` be a martingale on a cover for a filtration `ℱ` with
σ-finite initial level, on a nonzero space without atoms, with `f n ∈ Lᵖ`, `1 ≤ p < ∞`. Then for
every `ε > 0` there are a finite binary martingale `g` of some length `N` on an `ℱ 0`-measurable set
`s` of positive finite measure, extended by zero, and generations `t 0 < ⋯ < t n = N` such that
`‖f k - g (t k)‖_p < ε` in `Lᵖ(μ)` for every `k ≤ n`. If `f 0 = 0` almost everywhere, then
`g 0 = 0` almost everywhere. -/
theorem exists_binaryModel_strictMono_eLpNorm_sub_lt (hf : MartingaleOnCover f ℱ μ)
    [SigmaFinite (μ.trim (ℱ.le 0))] [NoAtoms μ] (hμ : μ ≠ 0) {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hn : MemLp (f n) p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Set Ω) (N : ℕ) (g : ℕ → Ω → E) (t : Fin (n + 1) → ℕ), MeasurableSet[ℱ 0] s ∧
      BinaryModel μ s N g ∧ StrictMono t ∧ t (Fin.last n) = N ∧
      (∀ k : Fin (n + 1), eLpNorm (f k - g (t k)) p μ < ε) ∧ (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) := by
  obtain ⟨s, G, u, hs, hpos, hfin, hu, hG, hstrict, hu0⟩ :=
    hf.exists_dyadic_martingale_restrict_eLpNorm_sub_lt hμ hp hp' hn hε
  obtain ⟨N, g, t, hg, ht, htN, hug, hg0⟩ :=
    exists_binaryModel_strictMono_ae_eq_of_not_le hu (fun j hj ↦ (hG j hj).1) hstrict
  have hsm : MeasurableSet s := ℱ.le 0 s hs
  -- Equality for the normalized restriction is equality in `μ` of the extensions by zero.
  have hind {v w : Ω → E} (h : v =ᵐ[(μ s)⁻¹ • μ.restrict s] w) :
      s.indicator v =ᵐ[μ] s.indicator w :=
    (ae_eq_restrict_iff_indicator_ae_eq hsm).1
      ((Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hfin.ne)).1 h)
  refine ⟨s, N, fun j ↦ s.indicator (g j), t, hs, (binaryModel_indicator_iff hsm hpos hfin).2 hg,
    ht, htN, fun k ↦ ?_, fun h0 ↦ by simpa using hind (hg0 (hu0 h0))⟩
  refine (eLpNorm_congr_ae ?_).trans_lt (hG k (Nat.lt_succ_iff.1 k.isLt)).2.2
  exact (EventuallyEq.refl _ (f k)).sub (hind (hug k)).symm

end TauCeti.MartingaleOnCover
