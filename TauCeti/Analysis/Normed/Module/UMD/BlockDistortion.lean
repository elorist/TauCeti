/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.NonUMD
import TauCeti.Analysis.RCLike.Pi
import TauCeti.Probability.Martingale.PaleyWalsh.InitialValue
import TauCeti.Probability.Martingale.PaleyWalsh.SupNorm
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Distortion of finite ℓ¹ blocks in UMD spaces

At any exponent from one through infinity, if a space with cube bound `C` contains an ℓ¹
block of dimension at least `2 ^ n` with distortion at most `D`, then `2 * n + 1 ≤ 3 * D * C`.
Consequently, uniformly bounded distortion in arbitrarily large dimensions forces the UMD
constant to be infinite.

The estimate comes from centering the binary witness `TauCeti.paleyWalshSupAmplitudes`.
Start each coordinate at `-1/2`. It alternates between `±1/2` until the first disagreement,
so its final magnitude is at most `3/2`. Negate the initial value and apply alternating
signs to the jumps. On the sampled diagonal this gives `n + 1/2`. Duality transfers the
resulting estimate on ℓ∞ to ℓ¹, including the conjugate endpoints.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, Theorem 4.2.19, pp. 294–296, for the binary construction.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

private theorem shifted_sup_bound {n : ℕ} {p : ℝ≥0∞} {C : ℝ≥0}
    (h : CubeBound ℝ ((Fin n → Bool) → ℝ) p C) (hp : p ≠ 0) :
    2 * (n : ℝ) + 1 ≤ 3 * C := by
  let x : (Fin n → Bool) → ℝ := fun _ ↦ -(1 / 2)
  let v := paleyWalshSupAmplitudes n
  let c (k : ℕ) := -((-1 : ℝ) ^ k)
  -- The extra first sign absorbs the initial vector into a zero-start cube test.
  have ht := cubeBound_iff.mp h (n + 1) (paleyWalshSymmetrizedAmplitudes x v) c
    (by simp [c])
  have heq : (fun k a ↦ c k • paleyWalshSymmetrizedAmplitudes x v k a) =
      paleyWalshSymmetrizedAmplitudes ((-1 : ℝ) • x)
        (fun k a ↦ (-1 : ℝ) ^ k • v k a) := by
    rw [paleyWalshSymmetrizedAmplitudes_smul x v (-1 : ℝ) (fun k _ ↦ (-1 : ℝ) ^ k)]
    funext k a
    cases k <;> simp [c, pow_succ]
  rw [heq, eLpNorm_paleyWalshCube_symmetrized, eLpNorm_paleyWalshCube_symmetrized,
    ← paleyWalshProcess_finiteWordBits, ← paleyWalshProcess_finiteWordBits] at ht
  let Y := paleyWalshProcess (finiteWordBits n) ((-1 : ℝ) • x)
    (fun k a ↦ (-1 : ℝ) ^ k • v k a) n
  have hdiag (w : Fin n → Bool) : ‖(1 / 2 + n : ℝ)‖ ≤ ‖Y w‖ := by
    have hd := paleyWalshProcess_sup_alternating_diagonal n w
    simp only [paleyWalshProcess_apply, zero_add] at hd
    simpa only [Y, paleyWalshProcess_apply, Pi.add_apply, Pi.neg_apply, v, hd,
      neg_one_smul, x, neg_neg] using norm_le_pi_norm (Y w) w
  have hlow := eLpNorm_mono (p := p) (μ := uniformOn Set.univ)
    (f := fun _ : Fin n → Bool ↦ (1 / 2 + n : ℝ)) aestronglyMeasurable_const hdiag
  have hhigh := eLpNorm_le_of_ae_bound (p := p) (μ := uniformOn Set.univ)
    (f := paleyWalshProcess (finiteWordBits n) x v n)
    .of_discrete (.of_forall (norm_paleyWalshProcess_sup_shift_le n))
  simp only [measure_univ, ENNReal.one_rpow, one_mul] at hhigh
  have hcomp := hlow.trans (ht.trans (mul_le_mul_right hhigh _))
  rw [eLpNorm_const _ hp (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
    Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at hcomp
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomp]

variable {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ≥0∞} {n : ℕ}

/-- On at least `2 ^ n` scalar coordinates the supremum-norm cube constant is at least
`(2 * n + 1) / 3` at every nonzero exponent. -/
theorem le_beta_pi_of_pow_le_card (hp : p ≠ 0) (hn : 2 ^ n ≤ Fintype.card ι) :
    ENNReal.ofReal ((2 * (n : ℝ) + 1) / 3) ≤ beta 𝕜 (ι → 𝕜) p := by
  obtain ⟨T⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℝ) (E := ℝ)
    (ι := Fin n → Bool) (ι' := ι) (by simpa using hn)
  refine le_trans ?_ ((T.beta_le p).trans (((piOfRealLI 𝕜 ι).beta_le p).trans beta_real_le))
  refine le_beta_iff.mpr fun C hC ↦ ENNReal.ofReal_le_coe.mpr ?_
  linarith [shifted_sup_bound hC hp]

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A finite ℓ¹ block with two-sided norm comparison constants `A` and `B` forces
the product of its distortion bound and any ambient cube bound to grow logarithmically
with the dimension. The two comparison constants need not be normalized. -/
theorem CubeBound.le_mul_of_piLp_one {C A B : ℝ≥0} (h : CubeBound 𝕜 E p C)
    (hp : 1 ≤ p) (hn : 2 ^ n ≤ Fintype.card ι)
    (T : PiLp 1 (fun _ : ι ↦ 𝕜) →ₗ[𝕜] E)
    (hlo : ∀ x, ‖x‖ ≤ A * ‖T x‖) (hhi : ∀ x, ‖T x‖ ≤ B * ‖x‖) :
    2 * (n : ℝ) + 1 ≤ 3 * (A * B : ℝ≥0) * C := by
  let q := ENNReal.conjExponent p
  have : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp).symm
  have hq : q ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne'
  have hb : ENNReal.ofReal ((2 * (n : ℝ) + 1) / 3) ≤ ((A * C * B : ℝ≥0) : ℝ≥0∞) := calc
    _ ≤ beta 𝕜 (ι → 𝕜) q := le_beta_pi_of_pow_le_card hq hn
    _ = beta 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) p := beta_lp_one_eq_beta_pi.symm
    _ = beta 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)) p := (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).beta_eq p
    _ ≤ _ := (h.of_norm_bounds T hlo hhi).beta_le
  have hreal := ENNReal.ofReal_le_coe.mp hb
  push_cast at hreal ⊢
  linarith

/-- A seminormed space containing arbitrarily large finite ℓ¹ blocks with uniformly
bounded distortion fails UMD at every exponent from one through infinity. -/
theorem beta_eq_top_of_l1_blocks (hp : 1 ≤ p) (D : ℝ≥0)
    (h : ∀ N : ℕ, ∃ m ≥ N, ∃ (T : PiLp 1 (fun _ : Fin m ↦ 𝕜) →ₗ[𝕜] E) (A B : ℝ≥0),
      A * B ≤ D ∧ (∀ x, ‖x‖ ≤ A * ‖T x‖) ∧ (∀ x, ‖T x‖ ≤ B * ‖x‖)) :
    beta 𝕜 E p = ∞ := by
  by_contra hfin
  obtain ⟨C, hC⟩ := beta_ne_top_iff.mp hfin
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (D : ℝ) * C)
  obtain ⟨m, hm, T, A, B, hD, hlo, hhi⟩ := h (2 ^ k)
  have hbound := hC.le_mul_of_piLp_one hp (n := k) (by simpa using hm) T hlo hhi
  have hle : 3 * ((A * B : ℝ≥0) : ℝ) * C ≤ 3 * (D : ℝ) * C := by gcongr
  linarith

end TauCeti.UMD
