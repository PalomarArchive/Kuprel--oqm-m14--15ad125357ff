module

public import M14.Defs
public import M14.HalfA

/-! # Circle averages as integrals over the line, and Cauchy averages of `log |a - w|` -/

open MeasureTheory Set

@[expose] public noncomputable section
namespace M14

/-- The Cauchy density of width `η`. -/
def cau (η y : ℝ) : ℝ := η / (Real.pi * (y ^ 2 + η ^ 2))

theorem cau_one_eq (y : ℝ) : cau 1 y = (2 * Real.pi)⁻¹ * |2 * (1 + y ^ 2)⁻¹| := by
  have h : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have := Real.pi_pos
  rw [abs_of_pos (by positivity), cau, one_pow, add_comm (y ^ 2) 1]
  field_simp

theorem cau_nonneg {η : ℝ} (hη : 0 < η) (y : ℝ) : 0 ≤ cau η y := by
  have := Real.pi_pos
  unfold cau
  positivity

/-- The half-angle substitution `u = (1 + i y) / (1 - i y)`. -/
theorem circleAverage_eq (f : ℂ → ℝ) : Real.circleAverage f 0 1 =
    ∫ y : ℝ, f ((1 + y * Complex.I) / (1 - y * Complex.I)) * cau 1 y := by
  have hpi := Real.pi_pos
  have hper : (fun θ => f (circleMap 0 1 θ)).Periodic (2 * Real.pi) :=
    fun x => by simp [periodic_circleMap 0 1 x]
  have h1 := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  rw [Real.circleAverage_def, h1, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, ← image_two_arctan,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (hasDerivAt_two_arctan y).hasDerivWithinAt) injective_two_arctan.injOn,
    setIntegral_univ, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  rw [circleMap_two_arctan, cau_one_eq, smul_eq_mul]
  ring

/-- The half-angle substitution keeps integrability. -/
theorem integrable_of_circleIntegrable {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1) :
    Integrable fun y : ℝ => f ((1 + y * Complex.I) / (1 - y * Complex.I)) * cau 1 y := by
  have hpi := Real.pi_pos
  have hper : (fun θ => f (circleMap 0 1 θ)).Periodic (2 * Real.pi) :=
    fun x => by simp [periodic_circleMap 0 1 x]
  have h1 := hper.intervalIntegrable₀ (by positivity) hf (-Real.pi) Real.pi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith), ← image_two_arctan,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (hasDerivAt_two_arctan y).hasDerivWithinAt) injective_two_arctan.injOn,
    integrableOn_univ] at h1
  refine (h1.const_mul (2 * Real.pi)⁻¹).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [circleMap_two_arctan, cau_one_eq, smul_eq_mul]
  ring

theorem cau_scale {η : ℝ} (hη : 0 < η) (y : ℝ) : cau η (η * y) = η⁻¹ * cau 1 y := by
  have := Real.pi_pos
  have h : (0 : ℝ) < y ^ 2 + 1 := by positivity
  unfold cau
  rw [show (η * y) ^ 2 + η ^ 2 = η ^ 2 * (y ^ 2 + 1) by ring, one_pow]
  field_simp

/-- Scaling of Cauchy averages: integrability. -/
theorem integrable_cau_scale {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ}
    (h : Integrable fun y => G (η * y) * cau 1 y) : Integrable fun a => G a * cau η a := by
  rw [← integrable_comp_mul_left_iff _ hη.ne']
  refine (h.const_mul η⁻¹).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [cau_scale hη]
  ring

/-- Scaling of Cauchy averages: the integral. -/
theorem integral_cau_scale {η : ℝ} (hη : 0 < η) (G : ℝ → ℝ) :
    ∫ a, G a * cau η a = ∫ y, G (η * y) * cau 1 y := by
  have h := Measure.integral_comp_mul_left (fun a => G a * cau η a) η
  have e : (fun y => G (η * y) * cau η (η * y)) = fun y => η⁻¹ * (G (η * y) * cau 1 y) := by
    funext y
    rw [cau_scale hη]
    ring
  rw [e, integral_const_mul, abs_of_pos (inv_pos.2 hη), smul_eq_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero hη.ne') h).symm

theorem integrable_cau {η : ℝ} (hη : 0 < η) : Integrable (cau η) := by
  have h := integrable_of_circleIntegrable (f := fun _ => 1) (circleIntegrable_const 1 0 1)
  simpa using integrable_cau_scale hη (G := fun _ => 1) h

theorem integral_cau {η : ℝ} (hη : 0 < η) : ∫ a, cau η a = 1 := by
  have h := circleAverage_eq fun _ => 1
  rw [Real.circleAverage_const] at h
  have h2 := integral_cau_scale hη fun _ => 1
  simp only [one_mul] at h h2
  rw [h2, ← h]

/-- The pointwise identity behind `integral_log_cau`. -/
theorem log_norm_moebius {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 ≤ w.im) {y : ℝ}
    (hy : ((η * y : ℝ) : ℂ) ≠ w) :
    Real.log ‖((η * y : ℝ) : ℂ) - w‖ = Real.log ‖w + η * Complex.I‖ +
      Real.log ‖(1 + y * Complex.I) / (1 - y * Complex.I) -
        -((w - η * Complex.I) / (w + η * Complex.I))‖ -
      Real.log ‖(1 + y * Complex.I) / (1 - y * Complex.I) - -1‖ := by
  have hD : (1 - y * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hW : w + η * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have e1 : (1 + y * Complex.I) / (1 - y * Complex.I) - -1 = 2 / (1 - y * Complex.I) := by
    field_simp
    ring
  have e2 : (1 + y * Complex.I) / (1 - y * Complex.I) -
      -((w - η * Complex.I) / (w + η * Complex.I)) =
      -(2 * (((η * y : ℝ) : ℂ) - w)) / ((1 - y * Complex.I) * (w + η * Complex.I)) := by
    rw [sub_neg_eq_add, div_add_div _ _ hD hW]
    congr 1
    push_cast
    linear_combination 2 * (y : ℂ) * η * Complex.I_sq
  have h3 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have h4 := norm_ne_zero_iff.2 hD
  have h5 := norm_ne_zero_iff.2 hW
  rw [e1, e2, norm_div, norm_neg, norm_mul, norm_mul, norm_div, Complex.norm_ofNat,
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

theorem norm_moebius_le {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖-((w - η * Complex.I) / (w + η * Complex.I))‖ ≤ 1 := by
  rw [norm_neg, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith [mul_nonneg hη.le hw]

theorem log_norm_add {η : ℝ} (w : ℂ) : Real.log ‖w + η * Complex.I‖ =
    Real.log (w.re ^ 2 + (w.im + η) ^ 2) / 2 := by
  have h : ‖w + η * Complex.I‖ ^ 2 = w.re ^ 2 + (w.im + η) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [← h, Real.log_pow]
  push_cast
  ring

/-- The upper half plane case, integrability and value together. -/
theorem log_cau_aux {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : 0 ≤ w.im) :
    (Integrable fun a : ℝ => Real.log ‖(a : ℂ) - w‖ * cau η a) ∧
    ∫ a : ℝ, Real.log ‖(a : ℂ) - w‖ * cau η a =
      Real.log (w.re ^ 2 + (w.im + η) ^ 2) / 2 := by
  set c : ℂ := -((w - η * Complex.I) / (w + η * Complex.I)) with hc
  set g : ℂ → ℝ := fun u => Real.log ‖w + η * Complex.I‖ + Real.log ‖u - c‖ -
    Real.log ‖u - -1‖ with hg
  have i0 : CircleIntegrable (fun _ : ℂ => Real.log ‖w + η * Complex.I‖) 0 1 :=
    circleIntegrable_const _ 0 1
  have i1 : CircleIntegrable (fun u : ℂ => Real.log ‖u - c‖) 0 1 :=
    by fun_prop
  have i2 : CircleIntegrable (fun u : ℂ => Real.log ‖u - -1‖) 0 1 :=
    by fun_prop
  have i01 : CircleIntegrable
      (fun u : ℂ => Real.log ‖w + η * Complex.I‖ + Real.log ‖u - c‖) 0 1 := i0.add i1
  have ig : CircleIntegrable g 0 1 := i01.sub i2
  have hae : (fun y : ℝ => g ((1 + y * Complex.I) / (1 - y * Complex.I)) * cau 1 y) =ᵐ[volume]
      fun y : ℝ => Real.log ‖((η * y : ℝ) : ℂ) - w‖ * cau 1 y := by
    filter_upwards [(countable_singleton (w.re / η)).ae_notMem volume] with y hy
    have hy' : ((η * y : ℝ) : ℂ) ≠ w := by
      intro h
      apply hy
      have := congrArg Complex.re h
      rw [Complex.ofReal_re] at this
      rw [mem_singleton_iff, eq_div_iff hη.ne', ← this]
      ring
    rw [log_norm_moebius hη hw hy']
  have hval : Real.circleAverage g 0 1 = Real.log ‖w + η * Complex.I‖ := by
    have a1 : Real.circleAverage (fun u : ℂ => Real.log ‖u - c‖) 0 1 = 0 := by
      rw [circleAverage_log_norm_sub_const_eq_posLog, Real.posLog_eq_zero_iff, abs_norm]
      exact norm_moebius_le hη hw
    have a2 : Real.circleAverage (fun u : ℂ => Real.log ‖u - -1‖) 0 1 = 0 := by
      rw [circleAverage_log_norm_sub_const_eq_posLog, Real.posLog_eq_zero_iff, abs_norm]
      simp
    rw [hg, Real.circleAverage_fun_sub i01 i2, Real.circleAverage_fun_add i0 i1, a1, a2,
      Real.circleAverage_const]
    ring
  constructor
  · exact integrable_cau_scale hη (G := fun a : ℝ => Real.log ‖(a : ℂ) - w‖)
      ((integrable_of_circleIntegrable ig).congr hae)
  · rw [integral_cau_scale hη (fun a : ℝ => Real.log ‖(a : ℂ) - w‖), ← integral_congr_ae hae,
      ← circleAverage_eq, hval, log_norm_add]

theorem norm_sub_abs_im (w : ℂ) (a : ℝ) : ‖(a : ℂ) - ⟨w.re, |w.im|⟩‖ = ‖(a : ℂ) - w‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]

theorem integrable_log_cau {η : ℝ} (hη : 0 < η) (w : ℂ) :
    Integrable fun a : ℝ => Real.log ‖(a : ℂ) - w‖ * cau η a := by
  have h := (log_cau_aux hη (w := ⟨w.re, |w.im|⟩) (abs_nonneg _)).1
  simpa only [norm_sub_abs_im] using h

theorem integral_log_cau {η : ℝ} (hη : 0 < η) (w : ℂ) :
    ∫ a : ℝ, Real.log ‖(a : ℂ) - w‖ * cau η a =
      Real.log (w.re ^ 2 + (|w.im| + η) ^ 2) / 2 := by
  have h := (log_cau_aux hη (w := ⟨w.re, |w.im|⟩) (abs_nonneg _)).2
  simpa only [norm_sub_abs_im] using h

theorem sqrt_abs_div_le (y : ℝ) :
    Real.sqrt |y| * cau 1 y ≤ 2 * (1 + ‖y‖) ^ (-(3 / 2) : ℝ) := by
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have ht : 0 < 1 + |y| := by positivity
  have e : (1 + ‖y‖) ^ (-(3 / 2) : ℝ) = Real.sqrt (1 + |y|) / (1 + |y|) ^ 2 := by
    rw [Real.norm_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub ht]
    norm_num
  have h1 : Real.sqrt |y| ≤ Real.sqrt (1 + |y|) := Real.sqrt_le_sqrt (by linarith)
  have h2 : cau 1 y ≤ 2 / (1 + |y|) ^ 2 := by
    unfold cau
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (1 + |y|) ^ 2 ≤ 2 * (y ^ 2 + 1 ^ 2) := by
      nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    nlinarith [mul_nonneg (sub_nonneg.2 hpi) (show (0 : ℝ) ≤ y ^ 2 + 1 ^ 2 by positivity)]
  rw [e]
  calc Real.sqrt |y| * cau 1 y ≤ Real.sqrt (1 + |y|) * (2 / (1 + |y|) ^ 2) :=
        mul_le_mul h1 h2 (cau_nonneg one_pos y) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem measurable_cau (η : ℝ) : Measurable (cau η) := by
  unfold cau
  fun_prop

theorem integrable_sqrt_cau {η : ℝ} (hη : 0 < η) :
    Integrable fun a : ℝ => Real.sqrt |a| * cau η a := by
  have h1 : Integrable fun y : ℝ => Real.sqrt |y| * cau 1 y := by
    have hb : Integrable fun y : ℝ => 2 * (1 + ‖y‖) ^ (-(3 / 2) : ℝ) :=
      (integrable_one_add_norm (by norm_num)).const_mul 2
    refine hb.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((Real.continuous_sqrt.measurable.comp measurable_norm).mul
        (measurable_cau 1)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cau_nonneg one_pos y))]
      exact sqrt_abs_div_le y
  refine integrable_cau_scale hη (G := fun a => Real.sqrt |a|) ?_
  refine (h1.const_mul (Real.sqrt η)).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [abs_mul, abs_of_pos hη, Real.sqrt_mul hη.le]
  ring

theorem abs_log_le_sqrt {x : ℝ} (hx : 0 ≤ x) : |Real.log x| ≤ 4 * Real.sqrt x - Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hs := Real.sqrt_pos.2 hx
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at h1
  rcases abs_cases (Real.log x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem sqrt_abs_sub_le (l a : ℝ) : Real.sqrt |l - a| ≤ Real.sqrt |l| + Real.sqrt |a| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt (abs_nonneg l)
  have h2 := Real.sq_sqrt (abs_nonneg a)
  nlinarith [abs_sub l a, mul_nonneg (Real.sqrt_nonneg |l|) (Real.sqrt_nonneg |a|)]

theorem integral_abs_log_cau_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ,
    ∫ a : ℝ, |Real.log (|l - a|)| * cau η a ≤ C * (1 + Real.sqrt |l|) := by
  set S : ℝ := ∫ a : ℝ, Real.sqrt |a| * cau η a with hS
  have hS0 : 0 ≤ S :=
    integral_nonneg fun a => mul_nonneg (Real.sqrt_nonneg _) (cau_nonneg hη a)
  refine ⟨4 + 4 * S + |Real.log η|, by positivity, fun l => ?_⟩
  have en : ∀ a : ℝ, ‖(a : ℂ) - (l : ℂ)‖ = |l - a| := fun a => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have i1 := (integrable_cau hη).const_mul (4 * Real.sqrt |l|)
  have i2 := (integrable_sqrt_cau hη).const_mul 4
  have i12 : Integrable fun a : ℝ =>
      4 * Real.sqrt |l| * cau η a + 4 * (Real.sqrt |a| * cau η a) := i1.add i2
  have i3 := integrable_log_cau hη (l : ℂ)
  have v3 := integral_log_cau hη (l : ℂ)
  simp only [en, Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_add] at i3 v3
  have hle : ∫ a : ℝ, |Real.log (|l - a|)| * cau η a ≤
      ∫ a : ℝ, (4 * Real.sqrt |l| * cau η a + 4 * (Real.sqrt |a| * cau η a) -
        Real.log |l - a| * cau η a) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun a =>
      mul_nonneg (abs_nonneg _) (cau_nonneg hη a)) (i12.sub i3)
      (Filter.Eventually.of_forall fun a => ?_)
    have h1 := abs_log_le_sqrt (abs_nonneg (l - a))
    have h2 := sqrt_abs_sub_le l a
    have h3 : |Real.log (|l - a|)| ≤
        4 * Real.sqrt |l| + 4 * Real.sqrt |a| - Real.log |l - a| := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (cau_nonneg hη a)
    simp only
    linarith
  have hv : ∫ a : ℝ, (4 * Real.sqrt |l| * cau η a + 4 * (Real.sqrt |a| * cau η a) -
        Real.log |l - a| * cau η a) =
      4 * Real.sqrt |l| + 4 * S - Real.log (l ^ 2 + η ^ 2) / 2 := by
    rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_cau hη, v3, mul_one]
  have hlog : Real.log η ≤ Real.log (l ^ 2 + η ^ 2) / 2 := by
    have h1 : Real.log (η ^ 2) ≤ Real.log (l ^ 2 + η ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg l])
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hr := Real.sqrt_nonneg |l|
  have ha := neg_abs_le (Real.log η)
  have hp := mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS0)
    (abs_nonneg (Real.log η))) hr
  rw [hv] at hle
  nlinarith

theorem integrable_log_sq (s : ℝ) :
    Integrable fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) := integrable_logSq_aux s

theorem integral_log_sq (s : ℝ) :
    ∫ v : ℝ, Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) = Real.pi * |s| := integral_logSq_aux s

end M14
