module

public import M14.Defs

/-! # Helpers for `M14.Half`: the map `y ↦ 2 arctan y`, the integral of `log (1 + s² v²) / v²` -/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section
namespace M14

/-- The point of the unit circle at the angle `2 arctan y`. -/
theorem circleMap_two_arctan (y : ℝ) : circleMap 0 1 (2 * Real.arctan y) =
    (1 + y * Complex.I) / (1 - y * Complex.I) := by
  have hcos := Real.cos_arctan_pos y
  have hs : Real.sin (Real.arctan y) = y * Real.cos (Real.arctan y) := by
    rw [Real.sin_arctan, Real.cos_arctan]; ring
  have hc : Real.cos (Real.arctan y) ^ 2 * (1 + y ^ 2) = 1 := by
    rw [Real.cos_sq_arctan]
    have : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hc' : (Real.cos (Real.arctan y) : ℂ) ^ 2 * (1 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hc
  have hD : (1 - y * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h : circleMap 0 1 (2 * Real.arctan y) =
      ((Real.cos (Real.arctan y) : ℂ) + (Real.sin (Real.arctan y) : ℂ) * Complex.I) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_natCast_mul]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    congr 1
    push_cast
    ring
  rw [h, hs, eq_div_iff hD, Complex.ofReal_mul]
  linear_combination (1 + y * Complex.I) * hc' -
    (1 + y * Complex.I) * (Real.cos (Real.arctan y) : ℂ) ^ 2 * y ^ 2 * Complex.I_sq

theorem image_two_arctan :
    (fun y : ℝ => 2 * Real.arctan y) '' univ = Ioo (-Real.pi) Real.pi := by
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan y
    have h2 := Real.arctan_lt_pi_div_two y
    constructor <;> simp only <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨Real.tan (x / 2), mem_univ _, ?_⟩
    simp only
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring

theorem hasDerivAt_two_arctan (y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * Real.arctan y) (2 * (1 + y ^ 2)⁻¹) y :=
  (Real.hasDerivAt_arctan' y).const_mul 2

theorem injective_two_arctan : Function.Injective fun y : ℝ => 2 * Real.arctan y := by
  intro a b h
  exact Real.arctan_injective (by simpa using h)

/-- The antiderivative of `log (1 + s² v²) / (2 v²)`. -/
def logSqPrim (s v : ℝ) : ℝ :=
  s * Real.arctan (s * v) - Real.log (1 + (v * s) ^ 2) / (2 * v)

theorem hasDerivAt_logSqPrim (s : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (logSqPrim s) (Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2)) v := by
  have hp : (1 + (v * s) ^ 2 : ℝ) ≠ 0 := by positivity
  have hp' : (1 + (s * v) ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => s * v) s v := by
    simpa using (hasDerivAt_id v).const_mul s
  have h2 : HasDerivAt (fun v : ℝ => v * s) s v := by
    simpa using (hasDerivAt_id v).mul_const s
  have h3 : HasDerivAt (fun v : ℝ => 2 * v) 2 v := by
    simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
  have h4 := (h1.arctan).const_mul s
  have h5 := (((h2.pow 2).const_add 1).log hp).div h3 (by positivity)
  refine (h4.sub h5).congr_deriv ?_
  have : (1 + (s * v) ^ 2 : ℝ) = 1 + (v * s) ^ 2 := by ring
  simp only [Pi.pow_apply]
  rw [this]
  field_simp
  ring

theorem logSqPrim_zero (s : ℝ) : logSqPrim s 0 = 0 := by simp [logSqPrim]

theorem tendsto_logSq_zero (s : ℝ) :
    Tendsto (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v)) (𝓝[≥] 0) (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => s ^ 2 * v) (𝓝[≥] 0) (𝓝 0) := by
    have : Tendsto (fun v : ℝ => s ^ 2 * v) (𝓝 0) (𝓝 (s ^ 2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have hv : 0 ≤ v := hv
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (v * s) ^ 2 by nlinarith [sq_nonneg (v * s)])
    positivity
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rcases (show 0 ≤ v from hv).eq_or_lt with rfl | hv
    · simp
    · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (v * s) ^ 2 by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (v * s)]

theorem tendsto_logSq_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v)) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop s⁻¹ (-s⁻¹) 1 (inv_ne_zero hs.ne')
  have h1 : Tendsto (fun v : ℝ => 1 + s * v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hs)
  have h := h0.comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (v * s) ^ 2 by nlinarith [sq_nonneg (v * s)])
    positivity
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have e : s⁻¹ * (1 + s * v) + -s⁻¹ = v := by field_simp; ring
    simp only [Function.comp, pow_one]
    rw [e]
    have hsv : 0 < s * v := by positivity
    have : Real.log (1 + (v * s) ^ 2) ≤ 2 * Real.log (1 + s * v) := by
      have h2 : Real.log ((1 + s * v) ^ 2) = 2 * Real.log (1 + s * v) := by
        rw [Real.log_pow]; norm_num
      rw [← h2]
      exact Real.log_le_log (by positivity) (by nlinarith)
    rw [div_le_div_iff₀ (by positivity) hv]
    nlinarith

theorem tendsto_logSqPrim {s : ℝ} (hs : 0 < s) :
    Tendsto (logSqPrim s) atTop (𝓝 (s * (Real.pi / 2))) := by
  have h1 : Tendsto (fun v : ℝ => s * v) atTop atTop := tendsto_id.const_mul_atTop hs
  have h2 := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1).const_mul s
  have h3 := h2.sub (tendsto_logSq_atTop hs)
  rw [sub_zero] at h3
  exact h3

theorem continuousWithinAt_logSqPrim (s : ℝ) : ContinuousWithinAt (logSqPrim s) (Ici 0) 0 := by
  have h1 : Tendsto (fun v : ℝ => s * Real.arctan (s * v)) (𝓝[≥] 0) (𝓝 0) := by
    have : Tendsto (fun v : ℝ => s * Real.arctan (s * v)) (𝓝 0) (𝓝 (s * Real.arctan (s * 0))) :=
      (continuous_const.mul (Real.continuous_arctan.comp
        (continuous_const.mul continuous_id))).tendsto 0
    simp only [mul_zero, Real.arctan_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h1.sub (tendsto_logSq_zero s)
  rw [sub_zero] at h2
  unfold ContinuousWithinAt
  rw [logSqPrim_zero]
  exact h2

theorem logSq_nonneg (s v : ℝ) : 0 ≤ Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (v * s) ^ 2 by nlinarith [sq_nonneg (v * s)])
  positivity

theorem integrableOn_logSq {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_logSqPrim s)
    (fun _ hx => hasDerivAt_logSqPrim s hx) (fun x _ => logSq_nonneg s x) (tendsto_logSqPrim hs)

theorem integral_Ioi_logSq {s : ℝ} (hs : 0 < s) :
    ∫ v in Ioi (0 : ℝ), Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) = s * (Real.pi / 2) := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_logSqPrim s)
    (fun _ hx => hasDerivAt_logSqPrim s hx) (fun x _ => logSq_nonneg s x) (tendsto_logSqPrim hs)
  rw [this, logSqPrim_zero, sub_zero]

/-- An even function that is integrable on the half line is integrable. -/
theorem integrable_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (h : IntegrableOn f (Ioi 0)) :
    Integrable f := by
  have h' : IntegrableOn f (Iio 0) := by
    have := IntegrableOn.comp_neg_Iio (c := 0) (f := f) (by simpa using h)
    simpa [hf] using this
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨h', Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h⟩

theorem logSq_abs (s : ℝ) : (fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2)) =
    fun v : ℝ => Real.log (1 + (v * |s|) ^ 2) / (2 * v ^ 2) := by
  funext v
  rw [mul_pow, mul_pow, sq_abs]

theorem integrable_logSq_aux (s : ℝ) :
    Integrable fun v : ℝ => Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [logSq_abs]
    exact integrable_of_even (fun x => by simp) (integrableOn_logSq (abs_pos.2 hs))

theorem integral_logSq_aux (s : ℝ) :
    ∫ v : ℝ, Real.log (1 + (v * s) ^ 2) / (2 * v ^ 2) = Real.pi * |s| := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [logSq_abs]
    have h := integral_comp_abs (f := fun v : ℝ => Real.log (1 + (v * |s|) ^ 2) / (2 * v ^ 2))
    rw [integral_Ioi_logSq (abs_pos.2 hs)] at h
    have e : (fun v : ℝ => Real.log (1 + (|v| * |s|) ^ 2) / (2 * |v| ^ 2)) =
        fun v : ℝ => Real.log (1 + (v * |s|) ^ 2) / (2 * v ^ 2) := by
      funext v
      rw [mul_pow, mul_pow, sq_abs v]
    simp only [e] at h
    rw [h]
    ring

end M14
