/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareFunction.Bounds
import TauCeti.Probability.Distributions.Geometric.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp constants for martingale square functions

For `p > 1` on any nonzero Banach space, bounding the terminal value by the square function
costs at least `p - 1`, and the reverse estimate costs at least `1 / (p - 1)`.
Together with the Hilbert space inequalities these give the optimal constants in the
respective ranges `2 ≤ p` and `1 < p ≤ 2`. The tests include the initial value.

We use the geometric stopping idea of `TauCeti.unitInterval.exists_binary_doob_counterexample`,
working directly with the geometric law. While still alive, the path grows by a factor
`r > 1` with probability `r ^ (-p)`. Otherwise it loses the fraction
`d = (r - 1) / (r ^ p - 1)` of its value and stops. Each possible exit time contributes
equally to the terminal p-th moment. In units of the last pre-exit value, the sum of
squared upward jumps tends to `(r - 1) / (r + 1)`, and the exit adds `d ^ 2`.
We first let the horizon tend to infinity, using Cesàro convergence of the normalized
moments. As `r` decreases to one, only this last contribution survives and `d` tends to `1 / p`.

## Reference

* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), Theorem 3.1, pp. 87–88.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace SquareFunction

variable {p r d : ℝ} {q : unitInterval}

/-- At time `n` the exit time `k` is known if it is strictly below `n`. -/
private def exitFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq n := MeasurableSpace.comap (min n) inferInstance
  mono' i j hij := MeasurableSpace.comap_le_comap_of_eq_comp (min i) .of_discrete
    (by ext k; simp [← min_assoc, min_eq_left hij])
  le' _ := Measurable.comap_le .of_discrete

private def path (r d : ℝ) (n k : ℕ) : ℝ :=
  if k < n then r ^ k * (1 - d) else r ^ n

private theorem path_memLp (hr : 1 < r) (hd : d ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (s : ℝ≥0∞) :
    MemLp (path r d n) s (geometricMeasure q) := by
  refine memLp_of_bounded (a := 0) (b := r ^ n) (.of_forall fun k ↦ ?_) .of_discrete s
  have := zero_lt_one.trans hr
  unfold path
  split_ifs with hk
  · exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hd.2),
      (mul_le_of_le_one_right (by positivity) (sub_le_self 1 hd.1)).trans
        (pow_le_pow_right₀ hr.le hk.le)⟩
  · exact ⟨by positivity, le_rfl⟩

private theorem path_step (r d : ℝ) (n k : ℕ) :
    path r d (n + 1) k - path r d n k =
      Set.indicator {n} (fun _ ↦ -(r ^ n * d)) k +
        Set.indicator {j | n + 1 ≤ j} (fun _ ↦ r ^ n * (r - 1)) k := by
  simp only [path, Set.indicator, Set.mem_singleton_iff, Set.mem_ofPred_eq, pow_succ]
  rcases lt_trichotomy k n with h | rfl | h
  · simp [h, h.ne, h.trans (Nat.lt_succ_self _), not_le.mpr (by omega : k < n + 1)]
  · simp
    ring
  · simp [not_lt.mpr h.le, h.ne', Nat.succ_le_of_lt h, not_lt.mpr (Nat.succ_le_of_lt h)]
    ring

private theorem martingale_path (hr : 1 < r) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ≠ 0) (hmean : (q : ℝ) * d = (1 - q) * (r - 1)) :
    Martingale (path r d) exitFiltration (geometricMeasure q) := by
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_)
    (fun n ↦ (path_memLp hr hd n 1).integrable le_rfl) ?_
  · have h : path r d n = path r d n ∘ min n := by
      ext k
      rcases lt_or_ge k n with hk | hk
      · simp [min_eq_right hk.le]
      · simp [min_eq_left hk, path, not_lt.mpr hk]
    rw [h]
    exact (Measurable.of_discrete.comp (comap_measurable (min n))).stronglyMeasurable
  intro n s hs
  obtain ⟨t, _, rfl⟩ := hs
  symm
  rw [← sub_eq_zero, ← integral_sub
    ((path_memLp hr hd (n + 1) 1).integrable le_rfl).integrableOn
    ((path_memLp hr hd n 1).integrable le_rfl).integrableOn]
  simp_rw [path_step]
  rw [integral_add ((integrable_const _).indicator (.of_discrete : MeasurableSet {n})).integrableOn
    ((integrable_const _).indicator (.of_discrete : MeasurableSet {j | n + 1 ≤ j})).integrableOn,
    setIntegral_indicator .of_discrete, setIntegral_indicator .of_discrete,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  by_cases hn : n ∈ t
  · rw [Set.inter_eq_right.mpr (by simp [hn]),
      Set.inter_eq_right.mpr (fun k hk ↦ by
        rw [Set.mem_preimage, min_eq_left (Nat.le_of_succ_le hk)]
        exact hn), geometricMeasure_real_singleton hq, Probability.geometricMeasure_real_Ici hq,
      pow_succ]
    linear_combination -((1 - (q : ℝ)) ^ n * r ^ n) * hmean
  · have hdis : Disjoint (min n ⁻¹' t) {j | n ≤ j} := by
      refine Set.disjoint_left.mpr fun k hk hnk ↦ hn ?_
      rw [Set.mem_ofPred_eq] at hnk
      rw [Set.mem_preimage, min_eq_left hnk] at hk
      exact hk
    rw [(hdis.mono_right (Set.singleton_subset_iff.mpr (le_refl n))).inter_eq,
      (hdis.mono_right (fun k hk ↦ Nat.le_of_succ_le hk)).inter_eq]
    simp

/-! ### The critical geometric weights -/

/-- The survival probability cancels the growth of the p-th power. -/
private theorem cancel_weight (hp : 0 < p) (hr : 0 < r)
    (hcrit : (1 - (q : ℝ)) * r ^ p = 1) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (r ^ k * x) ^ p * ENNReal.ofReal ((1 - (q : ℝ)) ^ k) =
      ENNReal.ofReal (x ^ p) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hx,
    ← Real.rpow_pow_comm hr.le, mul_comm, ← mul_assoc, ← mul_pow, hcrit, one_pow, one_mul]

/-- At each exit the normalized moment contributes the same weight `q`. There is
also a single term for all paths still growing at the horizon. -/
private theorem moment {E : Type*} [ENorm E] (hp : 0 < p) (hr : 0 < r)
    (hq : q ≠ 0) (hcrit : (1 - (q : ℝ)) * r ^ p = 1)
    (n : ℕ) (f : ℕ → E) {u : ℕ → ℝ} {v : ℝ} (hu : ∀ k, 0 ≤ u k) (hv : 0 ≤ v)
    (he : ∀ k < n, ‖f k‖ₑ = ENNReal.ofReal (r ^ k * u k))
    (hl : ∀ k ≥ n, ‖f k‖ₑ = ENNReal.ofReal (r ^ n * v)) :
    ∫⁻ k, ‖f k‖ₑ ^ p ∂geometricMeasure q =
      ENNReal.ofReal ((∑ k ∈ range n, (q : ℝ) * u k ^ p) + v ^ p) := by
  have hq₀ := q.property.1
  have hq₁ := sub_nonneg.mpr q.property.2
  rw [← lintegral_add_compl _ (s := (range n : Set ℕ)) .of_discrete, lintegral_finset,
    ENNReal.ofReal_add (sum_nonneg fun k _ ↦ by have := hu k; positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by have := hu k; positivity)]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [he k (mem_range.mp hk), geometricMeasure_singleton hq, ENNReal.ofReal_mul
      (pow_nonneg hq₁ _), ← mul_assoc, cancel_weight hp hr hcrit k (hu k),
      ENNReal.ofReal_mul hq₀, mul_comm]
  · have hs : (range n : Set ℕ)ᶜ = {k | n ≤ k} := by ext; simp
    rw [hs, setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (r ^ n * v) ^ p)
      .of_discrete (fun k hk ↦ by rw [hl k hk]), setLIntegral_const,
      ← ofReal_measureReal, Probability.geometricMeasure_real_Ici hq,
      cancel_weight hp hr hcrit n hv]

/-- Divide p-th moments by the time horizon and pass to the limit by Cesàro averaging.
A convergent normalized value on the surviving tail makes a vanishing contribution. -/
private theorem tendsto_moment {E : Type*} [ENorm E] [TopologicalSpace E]
    (hp : 0 < p) (hr : 0 < r) (hq : q ≠ 0) (hcrit : (1 - (q : ℝ)) * r ^ p = 1)
    (f : ℕ → ℕ → E) {u v : ℕ → ℝ} {a b : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (he : ∀ n k, k < n → ‖f n k‖ₑ = ENNReal.ofReal (r ^ k * u k))
    (hl : ∀ n k, n ≤ k → ‖f n k‖ₑ = ENNReal.ofReal (r ^ n * v n))
    (htu : Tendsto u atTop (𝓝 a)) (htv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)⁻¹ *
      eLpNorm (f n) (.ofReal p) (geometricMeasure q) ^ p)
      atTop (𝓝 (ENNReal.ofReal ((q : ℝ) * a ^ p))) := by
  have ht := ((htu.rpow_const (.inr hp.le)).const_mul (q : ℝ)).cesaro.add
    ((htv.rpow_const (.inr hp.le)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at ht
  refine (ENNReal.tendsto_ofReal ht).congr fun n ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top .of_discrete, ENNReal.toReal_ofReal hp.le, one_div,
    ENNReal.rpow_inv_rpow hp.ne', moment hp hr hq hcrit n _ hu (hv n) (he n) (hl n),
    ← ENNReal.ofReal_mul (by positivity), mul_add, div_eq_inv_mul]

/-! ### The square function at and before exit -/

/-- Squared jumps up to time `n` on a surviving path, divided by its squared value. -/
private def energy (r : ℝ) (n : ℕ) : ℝ :=
  (r - 1) / (r + 1) + 2 / (r + 1) * (r⁻¹ ^ n) ^ 2

private theorem energy_nonneg (hr : 1 < r) (n : ℕ) : 0 ≤ energy r n := by
  have := sub_pos.mpr hr
  have := zero_lt_one.trans hr
  unfold energy
  positivity

private theorem energy_eq (hr : 1 < r) (n : ℕ) :
    (r ^ n) ^ 2 * energy r n =
      1 + ∑ j ∈ range n, (r ^ (j + 1) - r ^ j) ^ 2 := by
  have := zero_lt_one.trans hr
  have hsum : ∑ j ∈ range n, (r ^ (j + 1) - r ^ j) ^ 2 =
      ((r ^ n) ^ 2 - 1) * ((r - 1) / (r + 1)) := by
    rw [pow_right_comm r n 2, ← geom_sum_mul, mul_assoc, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_right_comm r 2 j, pow_succ]
    field_simp
    ring
  rw [hsum, energy, inv_pow]
  field_simp
  ring

private theorem sum_sq_path (hr : 1 < r) (d : ℝ) (n k : ℕ) :
    1 + ∑ j ∈ range n, (path r d (j + 1) k - path r d j k) ^ 2 =
      if k < n then (r ^ k) ^ 2 * (energy r k + d ^ 2) else (r ^ n) ^ 2 * energy r n := by
  have halive (m : ℕ) (hm : m ≤ k) :
      1 + ∑ j ∈ range m, (path r d (j + 1) k - path r d j k) ^ 2 =
        (r ^ m) ^ 2 * energy r m := by
    rw [energy_eq hr]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk := (mem_range.mp hj).trans_le hm
    simp [path, not_lt.mpr hjk.le, not_lt.mpr (Nat.succ_le_of_lt hjk)]
  split_ifs with hk
  · rw [← sum_subset (range_mono (Nat.succ_le_of_lt hk)) (by
      intro j _ hj
      have hkj : k < j := by simp at hj; omega
      simp [path, hkj, hkj.trans (Nat.lt_succ_self _)]),
      sum_range_succ, ← add_assoc, halive k le_rfl]
    simp [path]
    ring
  · exact halive n (le_of_not_gt hk)

private theorem jumpNorm_path (hr : 1 < r) (d : ℝ) (n k : ℕ) :
    jumpNorm (path r d) n 2 k =
      if k < n then ENNReal.ofReal (r ^ k * √(energy r k + d ^ 2))
      else ENNReal.ofReal (r ^ n * √(energy r n)) := by
  have := zero_lt_one.trans hr
  have he := energy_nonneg hr
  apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  rw [jumpNorm_rpow _ _ two_ne_zero]
  have hzero : path r d 0 k = 1 := by simp [path]
  have hs (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [hzero, hs, one_pow, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_add zero_le_one (sum_nonneg fun _ _ ↦ sq_nonneg _), sum_sq_path hr]
  split_ifs <;> rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.rpow_two, mul_pow,
    Real.sq_sqrt (by first | exact he _ | exact add_nonneg (he _) (sq_nonneg _))]

private theorem tendsto_energy (hr : 1 < r) :
    Tendsto (energy r) atTop (𝓝 ((r - 1) / (r + 1))) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_lt_one.trans hr).le) (inv_lt_one_of_one_lt₀ hr)
  unfold energy
  simpa using ((ht.pow 2).const_mul (2 / (r + 1))).const_add ((r - 1) / (r + 1))

/-! ### The two limiting inequalities -/

/-- The choice of loss that centers the increments when the survival probability
is the reciprocal of the p-th power of the growth factor. -/
private def loss (p r : ℝ) : ℝ := (r - 1) / (r ^ p - 1)

private theorem parameters (hp : 1 < p) (hr : 1 < r) :
    loss p r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : unitInterval, q ≠ 0 ∧
      (1 - (q : ℝ)) * r ^ p = 1 ∧ (q : ℝ) * loss p r = (1 - q) * (r - 1) := by
  have hpow : r < r ^ p := Real.self_lt_rpow_of_one_lt hr hp
  have h := hr.trans hpow
  have h₀ := zero_lt_one.trans h
  have hq := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith)⟩,
    ⟨1 - (r ^ p)⁻¹, hq.le, sub_le_self _ (by positivity)⟩, ?_, ?_, ?_⟩
  · exact ne_of_gt hq
  · simp [h₀.ne']
  · simp only [sub_sub_cancel, loss]
    have := sub_pos.mpr h
    field_simp

private theorem tendsto_loss (hp : 1 < p) :
    Tendsto (loss p) (𝓝[>] 1) (𝓝 p⁻¹) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp
    (Real.hasDerivAt_rpow_const (x := 1) (.inr hp.le))).mono_left (nhdsGT_le_nhdsNE 1)
  simp only [slope_fun_def_field, Real.one_rpow, mul_one] at h
  unfold loss
  simpa only [inv_div] using h.inv₀ (zero_lt_one.trans hp).ne'

private theorem tendsto_exit_jumpNorm (hp : 1 < p) :
    Tendsto (fun r ↦ √((r - 1) / (r + 1) + loss p r ^ 2)) (𝓝[>] 1) (𝓝 p⁻¹) := by
  have h : Tendsto (fun r : ℝ ↦ (r - 1) / (r + 1)) (𝓝[>] 1) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa [Pi.div_def] using (ht.sub_const 1).div (ht.add_const 1) (by norm_num)
  simpa only [zero_add, Real.sqrt_sq (inv_nonneg.mpr (zero_lt_one.trans hp).le)] using
    (h.add ((tendsto_loss hp).pow 2)).sqrt

/-- A uniform comparison passes to the limits of the normalized moments.
The common exit probability cancels before taking p-th roots. -/
private theorem le_of_moments {a b : ℝ} {C : ℝ≥0} {x y : ℕ → ℝ≥0∞}
    (hp : 0 < p) (hq : q ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)⁻¹ * x n ^ p)
      atTop (𝓝 (ENNReal.ofReal ((q : ℝ) * a ^ p))))
    (hy : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)⁻¹ * y n ^ p)
      atTop (𝓝 (ENNReal.ofReal ((q : ℝ) * b ^ p))))
    (h : ∀ n, x n ≤ C * y n) : a ≤ C * b := by
  have hq₀ : 0 < (q : ℝ) := lt_of_le_of_ne q.property.1 fun he ↦ hq (Subtype.ext he.symm)
  have hlim := le_of_tendsto_of_tendsto' hx (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) ^ p)
    hy (.inr (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top))) fun n ↦ by
      rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (h n) hp.le)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hp.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    mul_left_comm, ← Real.mul_rpow C.coe_nonneg hb, mul_le_mul_iff_right₀ hq₀,
    Real.rpow_le_rpow_iff ha (by positivity) hp] at hlim
  exact hlim

/-- The exit values in the two inequalities after letting the horizon tend to infinity. -/
private theorem exit_bounds (hp : 1 < p) (hr : 1 < r) {C : ℝ≥0} :
    (MartingaleTypeBound ℝ 2 p C →
      1 - loss p r ≤ C * √((r - 1) / (r + 1) + loss p r ^ 2)) ∧
    (MartingaleCotypeBound ℝ 2 p C →
      √((r - 1) / (r + 1) + loss p r ^ 2) ≤ C * (1 - loss p r)) := by
  obtain ⟨hd, q, hq, hcrit, hmean⟩ := parameters hp hr
  have hp₀ := zero_lt_one.trans hp
  have hr₀ := zero_lt_one.trans hr
  have hd₁ := sub_nonneg.mpr hd.2
  have hf := (martingale_path hr hd hq hmean).martingaleOnCover
  have ht := tendsto_moment hp₀ hr₀ hq hcrit (path r (loss p r))
    (u := fun _ ↦ 1 - loss p r) (v := fun _ ↦ 1)
    (fun _ ↦ hd₁) (fun _ ↦ zero_le_one)
    (fun n k hk ↦ by
      rw [path, ite_eq_left hk, Real.eNorm_eq_ofReal (by positivity)])
    (fun n k hk ↦ by
      rw [path, ite_eq_right (not_lt.mpr hk), Real.eNorm_eq_ofReal (by positivity), mul_one])
    tendsto_const_nhds tendsto_const_nhds
  have hs := tendsto_moment hp₀ hr₀ hq hcrit (fun n ↦ jumpNorm (path r (loss p r)) n 2)
    (u := fun k ↦ √(energy r k + loss p r ^ 2)) (v := fun n ↦ √(energy r n))
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun n k hk ↦ by rw [eNorm_eq_self, jumpNorm_path hr, ite_eq_left hk])
    (fun n k hk ↦ by rw [eNorm_eq_self, jumpNorm_path hr, ite_eq_right (not_lt.mpr hk)])
    ((tendsto_energy hr).add_const _).sqrt (tendsto_energy hr).sqrt
  constructor
  · intro h
    exact le_of_moments hp₀ hq hd₁ (Real.sqrt_nonneg _) ht hs fun n ↦
      h.eLpNorm_le_of_martingaleOnCover (by norm_num) hp.le hf
        (fun j _ ↦ path_memLp hr hd j _)
  · intro h
    exact le_of_moments hp₀ hq (Real.sqrt_nonneg _) hd₁ hs ht fun n ↦
      h.eLpNorm_jumpNorm_le_of_martingaleOnCover (by norm_num) hp.le hf
        (fun j _ ↦ path_memLp hr hd j _)

end SquareFunction

open SquareFunction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
  {p : ℝ} {C : ℝ≥0}

/-- On any nonzero Banach space the terminal norm estimate by the square function
requires a constant at least `p - 1`. -/
theorem MartingaleTypeBound.sub_one_le (h : MartingaleTypeBound X 2 p C) :
    p - 1 ≤ (C : ℝ) := by
  by_cases hp : 1 < p
  · obtain ⟨x, hx⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
    have hℝ := h.of_linearIsometry (LinearIsometry.toSpanSingleton ℝ X hx)
    have hlim := le_of_tendsto_of_tendsto ((tendsto_loss hp).const_sub 1)
      ((tendsto_exit_jumpNorm hp).const_mul (C : ℝ))
      (eventually_mem_nhdsWithin.mono fun r hr ↦ (exit_bounds hp hr).1 hℝ)
    have hp₀ := zero_lt_one.trans hp
    field_simp at hlim
    linarith
  · exact (sub_nonpos.mpr (le_of_not_gt hp)).trans C.coe_nonneg

/-- On any nonzero Banach space the square function estimate by the terminal norm
requires a constant at least `p' - 1`, where `p'` is the conjugate exponent. -/
theorem MartingaleCotypeBound.conjExponent_sub_one_le (h : MartingaleCotypeBound X 2 p C) :
    Real.conjExponent p - 1 ≤ (C : ℝ) := by
  rw [Real.conjExponent]
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · exact (sub_nonpos.mpr ((div_le_one_of_neg (sub_neg.mpr hp)).mpr (by linarith))).trans
      C.coe_nonneg
  · simp
    linarith [C.coe_nonneg]
  obtain ⟨x, hx⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
  have hℝ := h.of_linearIsometry (LinearIsometry.toSpanSingleton ℝ X hx)
  have hlim := le_of_tendsto_of_tendsto (tendsto_exit_jumpNorm hp)
    (((tendsto_loss hp).const_sub 1).const_mul (C : ℝ))
    (eventually_mem_nhdsWithin.mono fun r hr ↦ (exit_bounds hp hr).2 hℝ)
  have hp₀ := zero_lt_one.trans hp
  have := sub_pos.mpr hp
  field_simp at hlim ⊢
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Nontrivial H]

/-- **Burkholder's sharp terminal value estimate** for a nonzero Hilbert space, `2 ≤ p`.
The inequality `‖fₙ‖ₚ ≤ C ‖Sₙ‖ₚ` holds on all finite probability spaces exactly for
`C ≥ p - 1`. -/
theorem martingaleTypeBound_two_hilbert_iff (hp : 2 ≤ p) :
    MartingaleTypeBound H 2 p C ↔ p - 1 ≤ (C : ℝ) := by
  refine ⟨fun h ↦ h.sub_one_le, fun h ↦ ?_⟩
  have hp₁ : 1 < p := by linarith
  have hle : Real.conjExponent p ≤ p := by
    rw [Real.conjExponent, div_le_iff₀ (sub_pos.mpr hp₁)]
    nlinarith
  exact (martingaleTypeBound_hilbert H hp₁).mono (by norm_num) le_rfl
    (by rwa [max_eq_left hle, Real.toNNReal_le_iff_le_coe])

/-- **Burkholder's sharp square function estimate** for a nonzero Hilbert space, `1 < p ≤ 2`.
The inequality `‖Sₙ‖ₚ ≤ C ‖fₙ‖ₚ` holds on all finite probability spaces exactly for
`C ≥ p' - 1`. -/
theorem martingaleCotypeBound_two_hilbert_iff (hp : 1 < p) (hp₂ : p ≤ 2) :
    MartingaleCotypeBound H 2 p C ↔ Real.conjExponent p - 1 ≤ (C : ℝ) := by
  refine ⟨fun h ↦ h.conjExponent_sub_one_le, fun h ↦ ?_⟩
  have hle : p ≤ Real.conjExponent p := by
    rw [Real.conjExponent, le_div_iff₀ (sub_pos.mpr hp)]
    nlinarith
  exact (martingaleCotypeBound_hilbert H hp).mono (by norm_num) le_rfl
    (by rwa [max_eq_right hle, Real.toNNReal_le_iff_le_coe])

end TauCeti
