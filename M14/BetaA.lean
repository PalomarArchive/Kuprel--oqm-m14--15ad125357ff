module

public import M14.Test

/-! # Helpers for the one-dimensional integrals -/

open MeasureTheory Set Filter Topology
open scoped Nat

@[expose] public noncomputable section
namespace M14

/-- The powers of `t * a + b` in the denominator win at infinity. -/
theorem beta_tendsto (j k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => t ^ j * ((t * a + b) ^ (j + k + 1))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t * a + b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const ha)
  have h2 : Tendsto (fun t : ℝ => (a ^ j)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
    have h3 := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero k)).comp h1)).const_mul ((a ^ j)⁻¹)
    rw [mul_zero] at h3
    exact h3
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have hs : 0 < t * a + b := by positivity
    have h4 : (t * a) ^ j ≤ (t * a + b) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith) j
    rw [mul_pow] at h4
    have h5 : t ^ j ≤ (a ^ j)⁻¹ * (t * a + b) ^ j := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h4
    calc t ^ j * ((t * a + b) ^ (j + k + 1))⁻¹
        ≤ ((a ^ j)⁻¹ * (t * a + b) ^ j) * ((t * a + b) ^ (j + k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (a ^ j)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹ := by
          rw [add_assoc, pow_add]
          have : (t * a + b) ^ j ≠ 0 := by positivity
          have : (t * a + b) ^ (k + 1) ≠ 0 := by positivity
          field_simp

/-- The derivative of a negative power of `t * a + b`. -/
theorem beta_deriv (N : ℕ) {a b t : ℝ} (h : t * a + b ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t * a + b) ^ N)⁻¹) (-(N * a * ((t * a + b) ^ (N + 1))⁻¹)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * a + b) a t := by
    simpa using ((hasDerivAt_id t).mul_const a).add_const b
  have h2 := (h1.fun_pow N).fun_inv (pow_ne_zero N h)
  refine h2.congr_deriv ?_
  cases N with
  | zero => simp
  | succ N =>
    rw [Nat.add_sub_cancel]
    generalize t * a + b = s at h
    field_simp
    ring

/-- The Beta integral, with shifted indices. -/
theorem beta_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹ =
        (j ! * k ! / (j + k + 1)! : ℝ) * (a ^ (j + 1) * b ^ (k + 1))⁻¹ := by
  have hs : ∀ t : ℝ, 0 ≤ t → 0 < t * a + b := fun t ht => by positivity
  induction j with
  | zero =>
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt
        (fun t : ℝ => -(((k + 1 : ℕ) : ℝ) * a)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹)
        (t ^ 0 * ((t * a + b) ^ (0 + k + 2))⁻¹) t := by
      intro t ht
      refine ((beta_deriv (k + 1) (hs t ht).ne').const_mul _).congr_deriv ?_
      have e : 0 + k + 2 = k + 1 + 1 := by omega
      rw [e, pow_zero, one_mul]
      have : ((k + 1 : ℕ) : ℝ) * a ≠ 0 := by positivity
      rw [neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ this, one_mul]
    have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ 0 * ((t * a + b) ^ (0 + k + 2))⁻¹ := by
      intro t ht
      have := hs t (le_of_lt ht)
      positivity
    have hl : Tendsto (fun t : ℝ => -(((k + 1 : ℕ) : ℝ) * a)⁻¹ * ((t * a + b) ^ (k + 1))⁻¹)
        atTop (𝓝 0) := by
      have := (beta_tendsto 0 k ha hb).const_mul (-(((k + 1 : ℕ) : ℝ) * a)⁻¹)
      simpa using this
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    simp only [zero_add, Nat.factorial_succ, Nat.factorial_zero, zero_mul]
    push_cast
    field_simp
    ring
  | succ j ih =>
    obtain ⟨hi, hv⟩ := ih
    have e : j + 1 + k + 2 = j + k + 2 + 1 := by omega
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt
        (fun t : ℝ => t ^ (j + 1) * ((t * a + b) ^ (j + k + 2))⁻¹)
        ((j + 1 : ℝ) * (t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) -
          ((j + k + 2 : ℕ) : ℝ) * a * (t ^ (j + 1) * ((t * a + b) ^ (j + 1 + k + 2))⁻¹)) t := by
      intro t ht
      refine ((hasDerivAt_pow (j + 1) t).fun_mul
        (beta_deriv (j + k + 2) (hs t ht).ne')).congr_deriv ?_
      rw [e, Nat.add_sub_cancel, Nat.cast_succ]
      ring
    have hi1 : IntegrableOn (fun t : ℝ => t ^ (j + 1) * ((t * a + b) ^ (j + 1 + k + 2))⁻¹)
        (Ioi 0) := by
      refine Integrable.mono' (hi.const_mul a⁻¹) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) ?_)
        intro t ht
        exact pow_ne_zero _ (hs t (le_of_lt ht)).ne'
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 < t := ht
        have h1 := hs t ht0.le
        rw [Real.norm_of_nonneg (by positivity), e]
        have h2 : t * (t * a + b)⁻¹ ≤ a⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ ha]
          linarith
        calc t ^ (j + 1) * ((t * a + b) ^ (j + k + 2 + 1))⁻¹
            = (t * (t * a + b)⁻¹) * (t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) := by
              rw [pow_succ (t * a + b), mul_inv, pow_succ t]
              ring
          _ ≤ a⁻¹ * (t ^ j * ((t * a + b) ^ (j + k + 2))⁻¹) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
    have hl := beta_tendsto (j + 1) k ha hb
    have e2 : j + 1 + k + 1 = j + k + 2 := by omega
    rw [e2] at hl
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd
      ((hi.const_mul _).sub (hi1.const_mul _)) hl
    rw [integral_sub (hi.const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul, hv, zero_pow (Nat.succ_ne_zero j), zero_mul, sub_zero] at hI
    refine ⟨hi1, ?_⟩
    have hN : ((j + k + 2 : ℕ) : ℝ) * a ≠ 0 := by positivity
    have h3 := (eq_of_sub_eq_zero hI).symm
    rw [mul_comm, ← eq_div_iff hN] at h3
    rw [h3, e2, Nat.factorial_succ (j + k + 1), Nat.factorial_succ j]
    have h4 : ((j + k + 1)! : ℝ) ≠ 0 := by positivity
    push_cast
    push_cast at hN
    field_simp
    ring

/-- The fundamental theorem of calculus on `(0, W)`. -/
theorem ioo_ftc {G g : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W) (hG : Continuous G)
    (hd : ∀ x ∈ Ioo 0 W, HasDerivAt G (g x) x) (hi : IntegrableOn g (Ioo 0 W)) :
    ∫ x in Ioo 0 W, g x = G W - G 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hW]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW hG.continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hW).2 hi)

theorem ioo_cont {g : ℝ → ℝ} (W : ℝ) (hg : Continuous g) : IntegrableOn g (Ioo 0 W) :=
  (hg.integrableOn_Icc (a := 0) (b := W)).mono_set Ioo_subset_Icc_self

theorem ioo_pow (s : ℕ) {W : ℝ} (hW : 0 < W) :
    ∫ v in Ioo 0 W, v ^ s = W ^ (s + 1) / (s + 1) := by
  have h := ioo_ftc (G := fun v => v ^ (s + 1) / (s + 1)) (g := fun v => v ^ s) hW.le
    (by fun_prop) (fun x _ => ?_) (ioo_cont W (by fun_prop))
  · rw [h]
    simp
  · refine ((hasDerivAt_pow (s + 1) x).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp

theorem ioo_rpow_int (s : ℕ) {c : ℝ} (hc : 0 < c) (W : ℝ) :
    IntegrableOn (fun v : ℝ => v ^ s * v ^ c) (Ioo 0 W) :=
  ioo_cont W ((continuous_pow s).mul (Real.continuous_rpow_const hc.le))

theorem ioo_rpow (s : ℕ) {c : ℝ} (hc : 0 < c) {W : ℝ} (hW : 0 < W) :
    ∫ v in Ioo 0 W, v ^ s * v ^ c = W ^ (s + 1) * W ^ c / (s + 1 + c) := by
  have h := ioo_ftc (G := fun v => v ^ (s + 1) * v ^ c / (s + 1 + c))
    (g := fun v => v ^ s * v ^ c) hW.le
    (((continuous_pow _).mul (Real.continuous_rpow_const hc.le)).div_const _) (fun x hx => ?_)
    (ioo_rpow_int s hc W)
  · rw [h]
    simp
  · have hx0 : 0 < x := hx.1
    refine (((hasDerivAt_pow (s + 1) x).fun_mul
      (Real.hasDerivAt_rpow_const (p := c) (Or.inl hx0.ne'))).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel, Real.rpow_sub_one hx0.ne']
    have : (s : ℝ) + 1 + c ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem ioo_log_int (s : ℕ) {W : ℝ} (hW : 0 < W) :
    IntegrableOn (fun v : ℝ => v ^ s * Real.log v) (Ioo 0 W) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hW.le).1
    (intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow s).continuousOn)

theorem ioo_log (s : ℕ) {W : ℝ} (hW : 0 < W) :
    ∫ v in Ioo 0 W, v ^ s * Real.log v =
      W ^ (s + 1) * Real.log W / (s + 1) - W ^ (s + 1) / (s + 1) ^ 2 := by
  have h := ioo_ftc
    (G := fun v => v ^ s * (v * Real.log v) / (s + 1) - v ^ (s + 1) / ((s : ℝ) + 1) ^ 2)
    (g := fun v => v ^ s * Real.log v) hW.le
    ((((continuous_pow _).mul Real.continuous_mul_log).div_const _).sub
      ((continuous_pow _).div_const _)) (fun x hx => ?_) (ioo_log_int s hW)
  · rw [h]
    simp only [zero_mul, mul_zero, zero_div, zero_pow (Nat.succ_ne_zero s), sub_zero]
    ring
  · have hx0 : 0 < x := hx.1
    have h1 : HasDerivAt (fun v : ℝ => v ^ (s + 1) * Real.log v / (s + 1) -
        v ^ (s + 1) / ((s : ℝ) + 1) ^ 2) (x ^ s * Real.log x) x := by
      refine ((((hasDerivAt_pow (s + 1) x).fun_mul (Real.hasDerivAt_log hx0.ne')).div_const
        _).fun_sub ((hasDerivAt_pow (s + 1) x).div_const _)).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp only [pow_succ]
    ring

end M14
