/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import TauCeti.Analysis.Complex.VerticalStrip.Poisson.Kernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Poisson representation on the unit vertical strip

A bounded function on the closed strip `0 ≤ re z ≤ 1`, holomorphic inside and continuous up to
the boundary, with values in a complex Banach space, is the sum of the Poisson integrals of its
two boundary traces: for `z = u + i v` with `0 < u < 1`,

`f z = ∫ P(u, t - v) f (i t) dt + ∫ P(1 - u, t - v) f (1 + i t) dt`,

where `P` is `TauCeti.stripPoissonKernel` (`DiffContOnCl.eq_stripPoisson_integrals`). This is the
representation from which the logarithmic boundary estimates for the complex interpolation method
are derived (Bergh–Löfström, Lemma 4.3.2).

## The argument

Fix `z = u + i v` and put `φ(w) = cos (π u) - cos (π (w - i v))`. In the closed strip, `φ`
vanishes only at `w = z`, where it has a simple zero with derivative `π sin (π u)`. Hence
`k(w) = π sin (π u) / φ(w)` has a simple pole of residue one at `z`, and on the two boundary lines
it equals `-2π P(u, t - v)` and `2π P(1 - u, t - v)`. The function `w ↦ k(w) (f(w) - f(z))` has a
removable singularity at `z`, written with `dslope`. Its integral over the boundary of the
rectangle `[0, 1] × [-R, R]` vanishes by Cauchy's theorem. As `R → ∞` the horizontal sides tend to
zero, because `f` is bounded and `|φ(x + i y)| ≥ π |y - v| - 1`, and the vertical sides give the
two Poisson integrals of `f - f(z)`. Since the masses `1 - u` and `u` add up to one, this is the
formula. No conformal map to the disc is needed.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, §4.3, pp. 93–94.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Appendix C.2, Lemma C.2.9.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines TauCeti.Complex.HadamardThreeLines MeasureTheory Set Filter
  Topology
open scoped Real ENNReal Interval

namespace TauCeti

private theorem sin_pi_mul_pos {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < Real.sin (π * u) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])

private theorem cosh_sub_cos_pos {u : ℝ} (hu : u ∈ Ioo 0 1) (t : ℝ) :
    0 < Real.cosh (π * t) - Real.cos (π * u) := by
  have hs := sin_pi_mul_pos hu
  nlinarith [Real.sin_sq_add_cos_sq (π * u), Real.cos_le_one (π * u), mul_pos hs hs,
    Real.one_le_cosh (π * t)]

/-! ### The holomorphic kernel attached to a point of the strip -/

section Kernel

/-- The denominator `φ(w) = cos (π u) - cos (π (w - i v))` of the holomorphic Poisson kernel
attached to `z = u + i v`, written as `cos (π (z - i v)) - cos (π (w - i v))`. -/
private def stripDenom (z w : ℂ) : ℂ :=
  Complex.cos (π * (z - z.im * I)) - Complex.cos (π * (w - z.im * I))

private theorem sub_im_mul_I (z : ℂ) : z - z.im * I = z.re := by
  rw [sub_eq_iff_eq_add, Complex.re_add_im]

private theorem hasDerivAt_stripDenom (z w : ℂ) :
    HasDerivAt (stripDenom z) (π * Complex.sin (π * (w - z.im * I))) w := by
  have h : HasDerivAt (fun w : ℂ => (π : ℂ) * (w - z.im * I)) π w := by
    simpa using ((hasDerivAt_id w).sub_const (z.im * I : ℂ)).const_mul (π : ℂ)
  exact (((Complex.hasDerivAt_cos _).comp w h).const_sub _).congr_deriv (by ring)

/-- In the closed strip, the denominator vanishes only at `z`. -/
private theorem stripDenom_ne_zero {z w : ℂ} (hz : z.re ∈ Ioo 0 1) (hw : w.re ∈ Icc 0 1)
    (hne : w ≠ z) : stripDenom z w ≠ 0 := by
  intro h
  rw [stripDenom, sub_eq_zero, Complex.cos_eq_cos_iff] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨k, hk | hk⟩ := h
  · have h' : w - z = 2 * k := by
      have := mul_left_cancel₀ hπ (hk.trans (by ring : 2 * (k : ℂ) * π + π * (z - z.im * I) =
        π * (2 * k + (z - z.im * I))))
      linear_combination this
    have hre : w.re - z.re = 2 * k := by simpa using congrArg Complex.re h'
    have h1 : k < 1 := by exact_mod_cast (by linarith [hz.1, hw.2] : (k : ℝ) < 1)
    have h2 : -1 < k := by exact_mod_cast (by linarith [hz.2, hw.1] : (-1 : ℝ) < k)
    obtain rfl : k = 0 := by omega
    exact hne (by simpa [sub_eq_zero] using h')
  · have h' : w + z = 2 * k + 2 * (z.im * I) := by
      have := mul_left_cancel₀ hπ (hk.trans (by ring : 2 * (k : ℂ) * π - π * (z - z.im * I) =
        π * (2 * k - (z - z.im * I))))
      linear_combination this
    have hre : w.re + z.re = 2 * k := by simpa using congrArg Complex.re h'
    have h1 : k < 1 := by exact_mod_cast (by linarith [hz.2, hw.2] : (k : ℝ) < 1)
    have h2 : 0 < k := by exact_mod_cast (by linarith [hz.1, hw.1] : (0 : ℝ) < k)
    omega

private theorem stripDenom_mul_I (z : ℂ) (t : ℝ) :
    stripDenom z (t * I) = (Real.cos (π * z.re) - Real.cosh (π * (t - z.im)) : ℝ) := by
  rw [stripDenom, sub_im_mul_I, show (π : ℂ) * (t * I - z.im * I) =
    ((π * (t - z.im) : ℝ) : ℂ) * I by push_cast; ring, Complex.cos_mul_I]
  push_cast
  rfl

private theorem stripDenom_one_add_mul_I (z : ℂ) (t : ℝ) :
    stripDenom z (1 + t * I) = (Real.cos (π * z.re) + Real.cosh (π * (t - z.im)) : ℝ) := by
  rw [stripDenom, sub_im_mul_I, show (π : ℂ) * (1 + t * I - z.im * I) =
    ((π * (t - z.im) : ℝ) : ℂ) * I + π by push_cast; ring, Complex.cos_add_pi, Complex.cos_mul_I]
  push_cast
  ring

/-- Far from the height of `z`, the denominator is large. -/
private theorem le_norm_stripDenom (z w : ℂ) : π * |w.im - z.im| - 1 ≤ ‖stripDenom z w‖ := by
  have h1 : π * |w.im - z.im| ≤ ‖Complex.cos (π * (w - z.im * I))‖ := by
    refine le_trans ?_ (Complex.abs_sinh_im_le_norm_cos _)
    have him : ((π : ℂ) * (w - z.im * I)).im = π * (w.im - z.im) := by simp
    rw [him, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
    exact Real.self_le_sinh_iff.2 (by positivity)
  have h2 : ‖Complex.cos (π * (z - z.im * I))‖ ≤ 1 := by
    rw [sub_im_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real,
      Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [stripDenom, norm_sub_rev]
  linarith [norm_sub_norm_le (Complex.cos (π * (w - z.im * I)))
    (Complex.cos (π * (z - z.im * I)))]

private theorem dslope_stripDenom_self (z : ℂ) :
    dslope (stripDenom z) z z = (π * Real.sin (π * z.re) : ℝ) := by
  rw [dslope_same, (hasDerivAt_stripDenom z z).deriv, sub_im_mul_I]
  push_cast
  rfl

private theorem dslope_stripDenom_ne_zero {z w : ℂ} (hz : z.re ∈ Ioo 0 1)
    (hw : w.re ∈ Icc 0 1) : dslope (stripDenom z) z w ≠ 0 := by
  rcases eq_or_ne w z with rfl | hne
  · rw [dslope_stripDenom_self]
    exact ofReal_ne_zero.2 (mul_pos Real.pi_pos (sin_pi_mul_pos hz)).ne'
  · rw [dslope_of_ne _ hne, slope_def_module, show stripDenom z z = 0 from sub_self _, sub_zero,
      smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 hne)) (stripDenom_ne_zero hz hw hne)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The function `w ↦ k(w) (f(w) - f(z))`, `k(w) = π sin (π u) / φ(w)`, with its removable
singularity at `z` filled in through `dslope`. -/
private def stripKernelSlope (f : ℂ → E) (z w : ℂ) : E :=
  (((π * Real.sin (π * z.re) : ℝ) : ℂ) / dslope (stripDenom z) z w) • dslope f z w

private theorem stripKernelSlope_of_ne (f : ℂ → E) {z w : ℂ} (hne : w ≠ z) :
    stripKernelSlope f z w =
      (((π * Real.sin (π * z.re) : ℝ) : ℂ) / stripDenom z w) • (f w - f z) := by
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne
  rw [stripKernelSlope, dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_module,
    slope_def_module, show stripDenom z z = 0 from sub_self _, sub_zero, smul_eq_mul, smul_smul]
  congr 1
  field_simp

private theorem stripKernelSlope_mul_I (f : ℂ → E) {z : ℂ} (hz : z.re ∈ Ioo 0 1) (t : ℝ) :
    stripKernelSlope f z (t * I) =
      (-(2 * π) * stripPoissonKernel z.re (t - z.im)) • (f (t * I) - f z) := by
  have hne : (t : ℂ) * I ≠ z := fun h => by simpa [← h] using hz.1.ne
  have hc := (cosh_sub_cos_pos hz (t - z.im)).ne'
  rw [stripKernelSlope_of_ne f hne, stripDenom_mul_I, ← ofReal_div, Complex.coe_smul,
    stripPoissonKernel_def, ← neg_sub, div_neg]
  congr 1
  field_simp

private theorem stripKernelSlope_one_add_mul_I (f : ℂ → E) {z : ℂ} (hz : z.re ∈ Ioo 0 1)
    (t : ℝ) :
    stripKernelSlope f z (1 + t * I) =
      (2 * π * stripPoissonKernel (1 - z.re) (t - z.im)) • (f (1 + t * I) - f z) := by
  have hne : 1 + (t : ℂ) * I ≠ z := fun h => by simpa [← h] using hz.2.ne'
  have hc : Real.cosh (π * (t - z.im)) + Real.cos (π * z.re) ≠ 0 := by
    have := cosh_sub_cos_pos (u := 1 - z.re) ⟨by linarith [hz.2], by linarith [hz.1]⟩ (t - z.im)
    rw [mul_one_sub, Real.cos_pi_sub, sub_neg_eq_add] at this
    exact this.ne'
  rw [stripKernelSlope_of_ne f hne, stripDenom_one_add_mul_I, ← ofReal_div, Complex.coe_smul,
    stripPoissonKernel_def, mul_one_sub, Real.sin_pi_sub, Real.cos_pi_sub, sub_neg_eq_add,
    add_comm (Real.cos _)]
  congr 1
  field_simp

/-- Away from the height of `z`, the kernel function is controlled by the size of `f`. -/
private theorem norm_stripKernelSlope_le (f : ℂ → E) {z w : ℂ} (hz : z.re ∈ Ioo 0 1) {M : ℝ}
    (hw : ‖f w‖ ≤ M) (hzM : ‖f z‖ ≤ M) {a : ℝ} (ha : 0 < a)
    (haw : a ≤ π * |w.im - z.im| - 1) :
    ‖stripKernelSlope f z w‖ ≤ π / a * (2 * M) := by
  have hne : w ≠ z := by
    rintro rfl
    simp only [sub_self, abs_zero, mul_zero, zero_sub] at haw
    linarith
  have hφ : a ≤ ‖stripDenom z w‖ := haw.trans (le_norm_stripDenom z w)
  rw [stripKernelSlope_of_ne f hne, norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos Real.pi_pos (sin_pi_mul_pos hz))]
  refine mul_le_mul (div_le_div₀ Real.pi_pos.le
    (mul_le_of_le_one_right Real.pi_pos.le (Real.sin_le_one _)) ha hφ) ?_ (norm_nonneg _)
    (div_pos Real.pi_pos ha).le
  linarith [norm_sub_le (f w) (f z)]

private theorem differentiable_stripDenom (z : ℂ) : Differentiable ℂ (stripDenom z) :=
  fun w => (hasDerivAt_stripDenom z w).differentiableAt

private theorem continuousOn_stripKernelSlope {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (verticalStrip 0 1)) {z : ℂ} (hz : z.re ∈ Ioo 0 1) :
    ContinuousOn (stripKernelSlope f z) (verticalClosedStrip 0 1) := by
  have hO : verticalStrip 0 1 ∈ 𝓝 z := (isOpen_verticalStrip 0 1).mem_nhds hz
  have hD : ContinuousOn (dslope (stripDenom z) z) univ :=
    (continuousOn_dslope univ_mem).2
      ⟨(differentiable_stripDenom z).continuous.continuousOn, differentiable_stripDenom z z⟩
  exact (continuousOn_const.div (hD.mono (subset_univ _)) fun w hw =>
    dslope_stripDenom_ne_zero hz (mem_verticalClosedStrip_iff.1 hw)).smul
    ((continuousOn_dslope (mem_of_superset hO (verticalStrip_subset_verticalClosedStrip 0 1))).2
      ⟨hf.continuousOn_verticalClosedStrip zero_lt_one, hf.differentiableOn.differentiableAt hO⟩)

private theorem differentiableOn_stripKernelSlope [CompleteSpace E] {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (verticalStrip 0 1)) {z : ℂ} (hz : z.re ∈ Ioo 0 1) :
    DifferentiableOn ℂ (stripKernelSlope f z) (verticalStrip 0 1) := by
  have hD : DifferentiableOn ℂ (dslope (stripDenom z) z) univ :=
    (differentiableOn_dslope univ_mem).2 (differentiable_stripDenom z).differentiableOn
  exact ((differentiableOn_const _).div (hD.mono (subset_univ _)) fun w hw =>
    dslope_stripDenom_ne_zero hz (Ioo_subset_Icc_self (mem_verticalStrip_iff.1 hw))).smul
    ((differentiableOn_dslope ((isOpen_verticalStrip 0 1).mem_nhds hz)).2 hf.differentiableOn)

/-- The integrals of the kernel function over horizontal segments at heights `h R`, `|h R| ≥ R`,
tend to zero. -/
private theorem tendsto_integral_stripKernelSlope_horizontal (f : ℂ → E) {z : ℂ}
    (hz : z.re ∈ Ioo 0 1) {M : ℝ} (hM : ∀ w ∈ verticalClosedStrip 0 1, ‖f w‖ ≤ M)
    {h : ℝ → ℝ} (hh : ∀ R, R ≤ |h R|) :
    Tendsto (fun R => ∫ x in (0 : ℝ)..1, stripKernelSlope f z (x + h R * I)) atTop (𝓝 0) := by
  set a : ℝ → ℝ := fun R => π * (R - |z.im|) - 1
  have ha : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ _
    ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop Real.pi_pos)
  have hlim : Tendsto (fun R => π / a R * (2 * M) * |1 - 0|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop ha).mul_const (2 * M * |(1 : ℝ) - 0|)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [ha.eventually_ge_atTop 1] with R hR
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le zero_le_one] at hx
  have hw : (x + h R * I : ℂ) ∈ verticalClosedStrip 0 1 :=
    mem_verticalClosedStrip_iff.2 (by simpa using Ioc_subset_Icc_self hx)
  refine norm_stripKernelSlope_le f hz (hM _ hw) (hM z ⟨hz.1.le, hz.2.le⟩) (by linarith) ?_
  have him : (x + h R * I : ℂ).im = h R := by simp
  rw [him]
  have : R - |z.im| ≤ |h R - z.im| := by linarith [abs_sub_abs_le_abs_sub (h R) z.im, hh R]
  nlinarith [Real.pi_pos]

/-- The Poisson integral of `g - x` on a boundary line, against the translated kernel scaled by
`c`. -/
private theorem integral_smul_stripPoissonKernel_sub [CompleteSpace E] {u : ℝ} (hu : u ∈ Ioo 0 1)
    (c v : ℝ) {g : ℝ → E} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : E) :
    Integrable (fun y => (c * stripPoissonKernel u (y - v)) • (g y - x)) ∧
      ∫ y, (c * stripPoissonKernel u (y - v)) • (g y - x) =
        c • ((∫ y, stripPoissonKernel u (y - v) • g y) - (1 - u) • x) := by
  have hP : Integrable fun y => stripPoissonKernel u (y - v) :=
    (integrable_stripPoissonKernel u).comp_sub_right v
  have h₁ : Integrable fun y => stripPoissonKernel u (y - v) • g y :=
    hP.smul_of_top_left (memLp_top_of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM))
  have h₂ : Integrable fun y => stripPoissonKernel u (y - v) • x := hP.smul_const x
  have heq : (fun y => (c * stripPoissonKernel u (y - v)) • (g y - x)) =
      fun y => c • (stripPoissonKernel u (y - v) • g y - stripPoissonKernel u (y - v) • x) := by
    funext y
    rw [mul_smul, smul_sub]
  rw [heq]
  refine ⟨(h₁.sub h₂).smul c, ?_⟩
  rw [integral_smul, integral_sub h₁ h₂, integral_smul_const,
    integral_sub_right_eq_self (stripPoissonKernel u), integral_stripPoissonKernel hu]

/-- Cauchy's theorem on the rectangles `[0, 1] × [-R, R]`, in the limit `R → ∞`: the integrals of
the kernel function over the two boundary lines agree. -/
private theorem integral_stripKernelSlope_one_add_mul_I_eq [CompleteSpace E] {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (verticalStrip 0 1)) {z : ℂ} (hz : z.re ∈ Ioo 0 1) {M : ℝ}
    (hM : ∀ w ∈ verticalClosedStrip 0 1, ‖f w‖ ≤ M)
    (h₀ : Integrable fun y : ℝ => stripKernelSlope f z (y * I))
    (h₁ : Integrable fun y : ℝ => stripKernelSlope f z (1 + y * I)) :
    ∫ y : ℝ, stripKernelSlope f z (1 + y * I) = ∫ y : ℝ, stripKernelSlope f z (y * I) := by
  have hrect (R : ℝ) := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (stripKernelSlope f z) ⟨0, -R⟩ ⟨1, R⟩
    ((continuousOn_stripKernelSlope hf hz).mono fun p hp => by
      have h1 : p.re ∈ [[(0 : ℝ), 1]] := hp.1
      rw [uIcc_of_le zero_le_one] at h1
      exact mem_verticalClosedStrip_iff.2 h1)
    ((differentiableOn_stripKernelSlope hf hz).mono fun p hp => by
      have h1 : p.re ∈ Ioo (min (0 : ℝ) 1) (max 0 1) := hp.1
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at h1
      exact mem_verticalStrip_iff.2 h1)
  dsimp only at hrect
  simp only [ofReal_one, ofReal_zero, zero_add] at hrect
  -- Let `R → ∞`: the horizontal sides vanish and the vertical sides converge.
  have hlim := (((tendsto_integral_stripKernelSlope_horizontal f hz hM (h := fun R => -R)
    fun R => by rw [abs_neg]; exact le_abs_self R).sub
    (tendsto_integral_stripKernelSlope_horizontal f hz hM (h := id) le_abs_self)).add
    ((intervalIntegral_tendsto_integral h₁ tendsto_neg_atTop_atBot tendsto_id).const_smul I)).sub
    ((intervalIntegral_tendsto_integral h₀ tendsto_neg_atTop_atBot tendsto_id).const_smul I)
  have hzero := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun R => (hrect R).symm)
  rw [sub_zero, zero_add, ← smul_sub, smul_eq_zero, sub_eq_zero] at hzero
  exact hzero.resolve_left I_ne_zero

end Kernel

end TauCeti

open TauCeti

/-- **Poisson representation on the strip.** A bounded function on the closed strip
`0 ≤ re z ≤ 1`, holomorphic inside and continuous up to the boundary, with values in a complex
Banach space, is recovered at each point `z` of the open strip as the sum of the Bochner integrals
of its two boundary traces against the strip Poisson densities `P(re z, · - im z)` and
`P(1 - re z, · - im z)`. -/
theorem DiffContOnCl.eq_stripPoisson_integrals {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : DiffContOnCl ℂ f (verticalStrip 0 1))
    (hb : Bornology.IsBounded (f '' verticalClosedStrip 0 1)) {z : ℂ} (hz : z.re ∈ Ioo 0 1) :
    f z = (∫ t : ℝ, stripPoissonKernel z.re (t - z.im) • f (t * I)) +
      ∫ t : ℝ, stripPoissonKernel (1 - z.re) (t - z.im) • f (1 + t * I) := by
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hM' : ∀ w ∈ verticalClosedStrip 0 1, ‖f w‖ ≤ M := fun w hw => hM _ (mem_image_of_mem f hw)
  have hcont := hf.continuousOn_verticalClosedStrip zero_lt_one
  have hmem₀ (t : ℝ) : (t * I : ℂ) ∈ verticalClosedStrip 0 1 :=
    mem_verticalClosedStrip_iff.2 (by simp)
  have hmem₁ (t : ℝ) : (1 + t * I : ℂ) ∈ verticalClosedStrip 0 1 :=
    mem_verticalClosedStrip_iff.2 (by simp)
  obtain ⟨hi₀, he₀⟩ := integral_smul_stripPoissonKernel_sub hz (-(2 * π)) z.im
    (g := fun t : ℝ => f (t * I)) (hcont.comp_continuous (by fun_prop) hmem₀)
    (fun t => hM' _ (hmem₀ t)) (f z)
  obtain ⟨hi₁, he₁⟩ := integral_smul_stripPoissonKernel_sub (u := 1 - z.re)
    ⟨by linarith [hz.2], by linarith [hz.1]⟩ (2 * π) z.im (g := fun t : ℝ => f (1 + t * I))
    (hcont.comp_continuous (by fun_prop) hmem₁) (fun t => hM' _ (hmem₁ t)) (f z)
  have hF₀ : (fun y : ℝ => stripKernelSlope f z (y * I)) = fun y =>
      (-(2 * π) * stripPoissonKernel z.re (y - z.im)) • (f (y * I) - f z) :=
    funext (stripKernelSlope_mul_I f hz)
  have hF₁ : (fun y : ℝ => stripKernelSlope f z (1 + y * I)) = fun y =>
      (2 * π * stripPoissonKernel (1 - z.re) (y - z.im)) • (f (1 + y * I) - f z) :=
    funext (stripKernelSlope_one_add_mul_I f hz)
  have hzero := integral_stripKernelSlope_one_add_mul_I_eq hf hz hM' (hF₀ ▸ hi₀) (hF₁ ▸ hi₁)
  rw [hF₀, hF₁, he₀, he₁] at hzero
  have h2π : (2 * π) ≠ 0 := by positivity
  rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_add, smul_eq_zero] at hzero
  rw [eq_comm, ← sub_eq_zero, ← hzero.resolve_left h2π]
  module
