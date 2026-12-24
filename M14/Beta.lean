module

public import M14.Test
public import M14.BetaA

/-! # One-dimensional integrals -/

open MeasureTheory Set
open scoped Nat

@[expose] public noncomputable section
namespace M14

theorem integrable_beta {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (j - 1) * ((t * a + b) ^ (j + k))⁻¹) (Ioi 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : j + 1 + (k + 1) = j + k + 2 := by omega
  rw [e, Nat.add_sub_cancel]
  exact (beta_aux ha hb j k).1

theorem integral_beta {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (j - 1) * ((t * a + b) ^ (j + k))⁻¹ =
      ((j - 1)! * (k - 1)! / (j + k - 1)! : ℝ) * (a ^ j * b ^ k)⁻¹ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : j + 1 + (k + 1) = j + k + 2 := by omega
  have e1 : j + k + 2 - 1 = j + k + 1 := by omega
  rw [e, e1, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact (beta_aux ha hb j k).2

/-- The integrand of `integral_beta_lap` is a sum of two Beta integrands. -/
theorem beta_lap_split (j k : ℕ) (a b : ℝ) :
    (fun t : ℝ => t ^ (j + 1 - 1) * ((t ^ 2 + 1) * ((((j + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) *
      (((j + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) * ((t * a + b) ^ (j + 1 + (k + 1) + 2))⁻¹))) =
    fun t : ℝ => ((j : ℝ) + k + 2) * (j + k + 3) *
        (t ^ (j + 2) * ((t * a + b) ^ (j + 2 + k + 2))⁻¹) +
      ((j : ℝ) + k + 2) * (j + k + 3) * (t ^ j * ((t * a + b) ^ (j + (k + 2) + 2))⁻¹) := by
  funext t
  have e1 : j + 1 + (k + 1) + 2 = j + k + 4 := by omega
  have e2 : j + 2 + k + 2 = j + k + 4 := by omega
  have e3 : j + (k + 2) + 2 = j + k + 4 := by omega
  rw [e1, e2, e3, Nat.add_sub_cancel]
  generalize ((t * a + b) ^ (j + k + 4))⁻¹ = s
  push_cast
  ring

theorem integrable_beta_lap {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : IntegrableOn (fun t : ℝ => t ^ (j - 1) *
      ((t ^ 2 + 1) * ((j + k) * (j + k + 1) * ((t * a + b) ^ (j + k + 2))⁻¹))) (Ioi 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [beta_lap_split]
  exact ((beta_aux ha hb (j + 2) k).1.const_mul _).add ((beta_aux ha hb j (k + 2)).1.const_mul _)

theorem integral_beta_lap {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (j - 1) *
      ((t ^ 2 + 1) * ((j + k) * (j + k + 1) * ((t * a + b) ^ (j + k + 2))⁻¹)) =
      ((j - 1)! * (k - 1)! / (j + k - 1)! : ℝ) *
        ((a ^ j * b ^ k)⁻¹ * (j * (j + 1) / a ^ 2 + k * (k + 1) / b ^ 2)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [beta_lap_split, integral_add ((beta_aux ha hb (j + 2) k).1.const_mul _)
    ((beta_aux ha hb j (k + 2)).1.const_mul _), integral_const_mul, integral_const_mul,
    (beta_aux ha hb (j + 2) k).2, (beta_aux ha hb j (k + 2)).2]
  have e1 : j + 1 + (k + 1) - 1 = j + k + 1 := by omega
  have e2 : j + 2 + k + 1 = j + k + 1 + 1 + 1 := by omega
  have e3 : j + (k + 2) + 1 = j + k + 1 + 1 + 1 := by omega
  rw [e1, e2, e3, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.factorial_succ (j + k + 1 + 1),
    Nat.factorial_succ (j + k + 1), Nat.factorial_succ (j + 1), Nat.factorial_succ j,
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  have h4 : ((j + k + 1)! : ℝ) ≠ 0 := by positivity
  push_cast
  generalize ((j + k + 1)! : ℝ) = F at h4
  have h5 : (j : ℝ) + k + 1 + 1 ≠ 0 := by positivity
  have h6 : (j : ℝ) + k + 1 + 1 + 1 ≠ 0 := by positivity
  have h7 : (j : ℝ) + k + 2 = j + k + 1 + 1 := by ring
  have h8 : (j : ℝ) + k + 3 = j + k + 1 + 1 + 1 := by ring
  rw [h7, h8]
  field_simp
  ring

/-- The cut `r = v ^ (-1/m)`. -/
def cut (m : ℕ) (v : ℝ) : ℝ := v ^ (-(1 / (m : ℝ)))

theorem base_pow {n m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) :
    (a ^ ((n : ℝ) / m) * b) ^ m = a ^ n * b ^ m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [mul_pow, ← Real.rpow_natCast (a ^ ((n : ℝ) / m)), ← Real.rpow_mul ha.le,
    div_mul_cancel₀ _ hm0, Real.rpow_natCast]

theorem div_cut (m : ℕ) {v : ℝ} (hv : 0 < v) (Y : ℝ) : Y / cut m v = Y * v ^ (1 / (m : ℝ)) := by
  rw [cut, Real.rpow_neg hv.le, div_inv_eq_mul]

theorem cut_pos (m : ℕ) {v : ℝ} (hv : 0 < v) : 0 < cut m v := Real.rpow_pos_of_pos hv _

theorem scaled_pow {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    (a ^ ((n : ℝ) / m) * b * v ^ (1 / (m : ℝ))) ^ m = a ^ n * b ^ m * v := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [mul_pow, base_pow hm ha, ← Real.rpow_natCast (v ^ (1 / (m : ℝ))), ← Real.rpow_mul hv.le,
    div_mul_cancel₀ _ hm0, Real.rpow_one]

/-- The point is below the cut exactly for `v < 1 / (a ^ n * b ^ m)`. -/
theorem lt_cut_iff {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    a ^ ((n : ℝ) / m) * b < cut m v ↔ v < (a ^ n * b ^ m)⁻¹ := by
  have h1 : 0 < a ^ ((n : ℝ) / m) := Real.rpow_pos_of_pos ha _
  have h2 : 0 < v ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hv _
  have h3 : 0 < a ^ n * b ^ m := by positivity
  rw [← div_lt_one (cut_pos m hv), div_cut m hv,
    ← pow_lt_one_iff_of_nonneg (by positivity) (by omega : m ≠ 0), scaled_pow hm ha hv,
    lt_inv_comm₀ hv h3, ← one_div, lt_div_iff₀ hv]

theorem scaled_one {n m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ ((n : ℝ) / m) * b * ((a ^ n * b ^ m)⁻¹) ^ (1 / (m : ℝ)) = 1 := by
  have h1 : 0 < a ^ ((n : ℝ) / m) := Real.rpow_pos_of_pos ha _
  have h3 : 0 < a ^ n * b ^ m := by positivity
  have h2 : 0 < ((a ^ n * b ^ m)⁻¹) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos (inv_pos.2 h3) _
  rw [← pow_eq_one_iff_of_nonneg (by positivity) (by omega : m ≠ 0),
    scaled_pow hm ha (inv_pos.2 h3), mul_inv_cancel₀ h3.ne']

theorem gLow_eq {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (h : v < (a ^ n * b ^ m)⁻¹) :
    gLow (n / m) (cut m v) (a, b) = a ^ ((n : ℝ) / m) * b * v ^ (1 / (m : ℝ)) - 1 -
      (Real.log (a ^ ((n : ℝ) / m) * b) + 1 / (m : ℝ) * Real.log v) := by
  have h1 : 0 < a ^ ((n : ℝ) / m) := Real.rpow_pos_of_pos ha _
  have h2 : 0 < v ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hv _
  simp only [gLow]
  rw [ite_eq_left ((lt_cut_iff hm ha hb hv).2 h), div_cut m hv, psi,
    Real.log_mul (by positivity) h2.ne', Real.log_rpow hv]

theorem lLow_eq {n m : ℕ} (hm : 1 ≤ m) {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (h : v < (a ^ n * b ^ m)⁻¹) :
    lLow (n / m) (cut m v) (a, b) = (n : ℝ) / m * (n / m - 1) / a ^ 2 *
      (a ^ ((n : ℝ) / m) * b * v ^ (1 / (m : ℝ))) + ((n : ℝ) / m / a ^ 2 + 1 / b ^ 2) := by
  simp only [lLow, lap]
  rw [ite_eq_left ((lt_cut_iff hm ha hb hv).2 h), div_cut m hv, Real.rpow_sub ha, Real.rpow_two]
  ring

/-- The integral of a combination of three functions. -/
theorem int_three {f g h : ℝ → ℝ} {S : Set ℝ} (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (hh : IntegrableOn h S) (x y z : ℝ) : ∫ v in S, (x * f v - y * g v - z * h v) =
      x * (∫ v in S, f v) - y * (∫ v in S, g v) - z * ∫ v in S, h v := by
  have h1 : IntegrableOn (fun v => x * f v - y * g v) S := (hf.const_mul x).sub (hg.const_mul y)
  rw [integral_sub h1 (hh.const_mul z), integral_sub (hf.const_mul x) (hg.const_mul y),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- `v ^ s` times the piece below the cut, split into elementary terms. -/
theorem low_split {n m : ℕ} (hm : 1 ≤ m) (s : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    EqOn (fun v => v ^ s * gLow (n / m) (cut m v) (a, b))
      (fun v => a ^ ((n : ℝ) / m) * b * (v ^ s * v ^ (1 / (m : ℝ))) -
        (1 + Real.log (a ^ ((n : ℝ) / m) * b)) * v ^ s - 1 / (m : ℝ) * (v ^ s * Real.log v))
      (Ioo 0 (a ^ n * b ^ m)⁻¹) := by
  intro v hv
  simp only
  rw [gLow_eq hm ha hb hv.1 hv.2]
  ring

theorem low_zero {n m : ℕ} (hm : 1 ≤ m) (s : ℕ) {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ v ∈ Ioo 0 V \ Ioo 0 (a ^ n * b ^ m)⁻¹,
      v ^ s * gLow (n / m) (cut m v) (a, b) = 0 := by
  intro v hv
  have h : ¬ a ^ ((n : ℝ) / m) * b < cut m v := fun h =>
    hv.2 ⟨hv.1.1, (lt_cut_iff hm ha hb hv.1.1).1 h⟩
  simp only [gLow]
  rw [ite_eq_right h, mul_zero]

theorem lLow_zero {n m : ℕ} (hm : 1 ≤ m) (s : ℕ) {a b V : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ v ∈ Ioo 0 V \ Ioo 0 (a ^ n * b ^ m)⁻¹,
      v ^ s * lLow (n / m) (cut m v) (a, b) = 0 := by
  intro v hv
  have h : ¬ a ^ ((n : ℝ) / m) * b < cut m v := fun h =>
    hv.2 ⟨hv.1.1, (lt_cut_iff hm ha hb hv.1.1).1 h⟩
  simp only [lLow]
  rw [ite_eq_right h, mul_zero]

theorem integrable_low {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {a b V : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IntegrableOn (fun v => v ^ (k - 1) * gLow (n / m) (cut m v) (a, b)) (Ioo 0 V) := by
  have _ := hn
  have _ := hk
  have hW : 0 < (a ^ n * b ^ m)⁻¹ := by positivity
  have hc : 0 < 1 / (m : ℝ) := by positivity
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Ioo 0 (a ^ n * b ^ m)⁻¹) ?_
    measurableSet_Ioo (low_zero hm (k - 1) ha hb)
  refine IntegrableOn.congr_fun ?_ (low_split hm (k - 1) ha hb).symm measurableSet_Ioo
  exact (((ioo_rpow_int (k - 1) hc _).const_mul _).sub
    ((ioo_cont _ (continuous_pow (k - 1))).const_mul _)).sub
    ((ioo_log_int (k - 1) hW).const_mul _)

theorem integral_low {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {a b V : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hV : (a ^ n * b ^ m)⁻¹ ≤ V) :
    ∫ v in Ioo 0 V, v ^ (k - 1) * gLow (n / m) (cut m v) (a, b) =
      (a ^ (n * k) * b ^ (m * k))⁻¹ / (m * k ^ 2 * (m * k + 1)) := by
  have _ := hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have hW : 0 < (a ^ n * b ^ m)⁻¹ := by positivity
  have hc : 0 < 1 / (m : ℝ) := by positivity
  have hY : 0 < a ^ ((n : ℝ) / m) * b := mul_pos (Real.rpow_pos_of_pos ha _) hb
  have hone := scaled_one (n := n) hm ha hb
  have hlog : Real.log (a ^ ((n : ℝ) / m) * b) =
      -(1 / (m : ℝ) * Real.log (a ^ n * b ^ m)⁻¹) := by
    have h := congrArg Real.log hone
    rw [Real.log_mul hY.ne' (Real.rpow_pos_of_pos hW _).ne', Real.log_rpow hW, Real.log_one] at h
    linarith
  have hX : (a ^ (n * (k + 1)) * b ^ (m * (k + 1)))⁻¹ = ((a ^ n * b ^ m)⁻¹) ^ (k + 1) := by
    rw [pow_mul, pow_mul, ← mul_pow, inv_pow]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo_right hV) (low_zero hm k ha hb),
    setIntegral_congr_fun measurableSet_Ioo (low_split hm k ha hb),
    int_three (ioo_rpow_int k hc _) (ioo_cont _ (continuous_pow k)) (ioo_log_int k hW),
    ioo_pow k hW, ioo_rpow k hc hW, ioo_log k hW, hlog, hX]
  generalize a ^ ((n : ℝ) / m) * b = Y at hone
  generalize (a ^ n * b ^ m)⁻¹ = W at hone
  have h1 : Y * (W ^ (k + 1) * W ^ (1 / (m : ℝ)) / (k + 1 + 1 / m)) =
      W ^ (k + 1) / (k + 1 + 1 / m) := by
    rw [mul_div_assoc', mul_left_comm, hone, mul_one]
  rw [h1]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) * (k + 1) + 1 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 + 1 / m = (m * (k + 1) + 1) / m := by field_simp
  rw [h3]
  push_cast
  field_simp
  ring

theorem integral_low_lap {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {a b V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hV : (a ^ n * b ^ m)⁻¹ ≤ V) :
    ∫ v in Ioo 0 V, v ^ (k - 1) * lLow (n / m) (cut m v) (a, b) =
      (a ^ (n * k) * b ^ (m * k))⁻¹ *
        ((n * k) * (n * k + 1) / a ^ 2 + (m * k) * (m * k + 1) / b ^ 2)
        / (m * k ^ 2 * (m * k + 1)) := by
  have _ := hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  have hW : 0 < (a ^ n * b ^ m)⁻¹ := by positivity
  have hc : 0 < 1 / (m : ℝ) := by positivity
  have hone := scaled_one (n := n) hm ha hb
  have hX : (a ^ (n * (k + 1)) * b ^ (m * (k + 1)))⁻¹ = ((a ^ n * b ^ m)⁻¹) ^ (k + 1) := by
    rw [pow_mul, pow_mul, ← mul_pow, inv_pow]
  have hsplit : EqOn (fun v => v ^ k * lLow (n / m) (cut m v) (a, b))
      (fun v => (n : ℝ) / m * (n / m - 1) / a ^ 2 * (a ^ ((n : ℝ) / m) * b) *
        (v ^ k * v ^ (1 / (m : ℝ))) + ((n : ℝ) / m / a ^ 2 + 1 / b ^ 2) * v ^ k)
      (Ioo 0 (a ^ n * b ^ m)⁻¹) := by
    intro v hv
    simp only
    rw [lLow_eq hm ha hb hv.1 hv.2]
    ring
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo_right hV) (lLow_zero hm k ha hb),
    setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add
    ((ioo_rpow_int k hc _).const_mul _) ((ioo_cont _ (continuous_pow k)).const_mul _),
    integral_const_mul, integral_const_mul, ioo_pow k hW, ioo_rpow k hc hW, hX]
  generalize a ^ ((n : ℝ) / m) * b = Y at hone
  generalize (a ^ n * b ^ m)⁻¹ = W at hone
  have h1 : Y * (W ^ (k + 1) * W ^ (1 / (m : ℝ)) / (k + 1 + 1 / m)) =
      W ^ (k + 1) / (k + 1 + 1 / m) := by
    rw [mul_div_assoc', mul_left_comm, hone, mul_one]
  rw [mul_assoc _ Y, h1]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) * (k + 1) + 1 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 + 1 / m = (m * (k + 1) + 1) / m := by field_simp
  rw [h3]
  push_cast
  field_simp
  ring

/-- Cut an integral over `(0, R)` down to `(0, Y)` when the integrand vanishes above `Y`. -/
theorem ioo_shrink {f : ℝ → ℝ} {Y R : ℝ} (h : Y ≤ R) (h0 : ∀ r, Y < r → f r = 0) :
    ∫ r in Ioo 0 R, f r = ∫ r in Ioo 0 Y, f r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right h) fun r hr => h0 r ?_
  by_contra hc
  exact hr.2 ⟨hr.1.1, not_lt.1 hc⟩

theorem integral_up {n m : ℕ} (hm : 2 ≤ m) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : a ^ ((n : ℝ) / m) * b ≤ R) :
    ∫ r in Ioo 0 R, r ^ (m - 1) * gUp (n / m) r (a, b) =
      a ^ n * b ^ m / (m ^ 2 * (m - 1)) := by
  have hY : 0 < a ^ ((n : ℝ) / m) * b := mul_pos (Real.rpow_pos_of_pos ha _) hb
  rw [← base_pow (n := n) (by omega : 1 ≤ m) ha, ioo_shrink hR fun r hr => by
    simp only [gUp]
    rw [ite_eq_left hr, mul_zero]]
  have hsplit : EqOn (fun r => r ^ (m - 1) * gUp (n / m) r (a, b))
      (fun r => a ^ ((n : ℝ) / m) * b * r ^ (m - 2) -
        (1 + Real.log (a ^ ((n : ℝ) / m) * b)) * r ^ (m - 1) - (-1) * (r ^ (m - 1) * Real.log r))
      (Ioo 0 (a ^ ((n : ℝ) / m) * b)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    simp only [gUp]
    rw [ite_eq_right (not_lt.2 hr.2.le), psi, Real.log_div hY.ne' hr0.ne']
    have e : m - 1 = m - 2 + 1 := by omega
    rw [e, pow_succ]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit]
  generalize a ^ ((n : ℝ) / m) * b = Y at hY
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have e : q + 2 - 1 = q + 1 := by omega
  rw [e, Nat.add_sub_cancel, int_three (ioo_cont _ (continuous_pow q))
    (ioo_cont _ (continuous_pow (q + 1))) (ioo_log_int (q + 1) hY),
    ioo_pow q hY, ioo_pow (q + 1) hY, ioo_log (q + 1) hY]
  push_cast
  have h1 : (q : ℝ) + 2 - 1 = q + 1 := by ring
  have h2 : (q : ℝ) + 1 + 1 = q + 2 := by ring
  rw [h1, h2]
  field_simp
  ring

theorem integral_up_lap {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : a ^ ((n : ℝ) / m) * b ≤ R) :
    ∫ r in Ioo 0 R, r ^ (m - 1) * lUp (n / m) r (a, b) =
      (n * (n - 1) * a ^ (n - 2) * b ^ m + m * (m - 1) * a ^ n * b ^ (m - 2)) /
        (m ^ 2 * (m - 1)) := by
  have hY : 0 < a ^ ((n : ℝ) / m) * b := mul_pos (Real.rpow_pos_of_pos ha _) hb
  have hbase := base_pow (n := n) (b := b) (by omega : 1 ≤ m) ha
  rw [ioo_shrink hR fun r hr => by
    simp only [lUp]
    rw [ite_eq_left hr, mul_zero]]
  have hsplit : EqOn (fun r => r ^ (m - 1) * lUp (n / m) r (a, b))
      (fun r => (n : ℝ) / m * (n / m - 1) / a ^ 2 * (a ^ ((n : ℝ) / m) * b) * r ^ (m - 2) +
        ((n : ℝ) / m / a ^ 2 + 1 / b ^ 2) * r ^ (m - 1))
      (Ioo 0 (a ^ ((n : ℝ) / m) * b)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    simp only [lUp, lap]
    rw [ite_eq_right (not_lt.2 hr.2.le), Real.rpow_sub ha, Real.rpow_two]
    have e : m - 1 = m - 2 + 1 := by omega
    rw [e, pow_succ]
    generalize a ^ ((n : ℝ) / m) = P
    generalize (n : ℝ) / m = p
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit]
  generalize a ^ ((n : ℝ) / m) * b = Y at hY hbase
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : q + 2 - 1 = q + 1 := by omega
  rw [e, Nat.add_sub_cancel, Nat.add_sub_cancel, integral_add
    ((ioo_cont _ (continuous_pow q)).const_mul _)
    ((ioo_cont _ (continuous_pow (q + 1))).const_mul _), integral_const_mul,
    integral_const_mul, ioo_pow q hY, ioo_pow (q + 1) hY]
  have h3 : ∀ c : ℝ, c * Y * (Y ^ (q + 1) / ((q : ℝ) + 1)) = c * Y ^ (q + 2) / (q + 1) := by
    intro c
    ring
  have h4 : Y ^ (q + 1 + 1) = Y ^ (q + 2) := rfl
  rw [h3, h4, hbase]
  push_cast
  have h1 : (q : ℝ) + 2 - 1 = q + 1 := by ring
  have h2 : (q : ℝ) + 1 + 1 = q + 2 := by ring
  rw [h1, h2, pow_add a, pow_add b]
  field_simp
  ring

end M14
