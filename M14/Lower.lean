module

public import M14.Moments
public import M14.Raney
public import M14.LowerB

/-! # The lower piece decreases as `B` grows -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The difference of the lower pieces is nonnegative against nonnegative polynomials. -/
theorem poly_test {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (P₁ : Planar A B₁) (P₂ : Planar A B₂) (hle : (B₂ - B₁).PosSemidef)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ρ : Measure ℝ} (hρ : IsProbabilityMeasure ρ) {Y : ℝ}
    (hY : ∀ᵐ y ∂ρ, y ∈ Icc 0 Y)
    (hmom : ∀ k : ℕ, ∫ y, y ^ k ∂ρ = (((n + m) * k).choose (n * k) : ℝ) / (m * k + 1)) {V : ℝ}
    (hV₁ : (P₁.lo ^ (n + m))⁻¹ ≤ V) (hV₂ : (P₂.lo ^ (n + m))⁻¹ ≤ V)
    (hV : Y * (P₁.lo ^ (n + m))⁻¹ ≤ V) (q : Polynomial ℝ) (hq : ∀ x ∈ Icc 0 V, 0 ≤ q.eval x) :
    0 ≤ ∫ v in Ioo 0 V, q.eval v * (P₁.F n m v - P₂.F n m v) := by
  have I1 := fun j : ℕ => integrableOn_cont_mul (P₁.integrable_F hn hm V) (continuous_pow j)
  have I2 := fun j : ℕ => integrableOn_cont_mul (P₂.integrable_F hn hm V) (continuous_pow j)
  have Iρ : ∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) ρ := by
    intro k
    refine Integrable.of_mem_Icc 0 (Y ^ k) (measurable_id.pow_const k).aemeasurable ?_
    filter_upwards [hY] with y hy
    exact ⟨pow_nonneg hy.1 _, pow_le_pow_left₀ hy.1 hy.2 _⟩
  have e1 : ∫ v in Ioo 0 V, q.eval v * (P₁.F n m v - P₂.F n m v) =
      ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j *
        ((∫ v in Ioo 0 V, v ^ j * P₁.F n m v) - ∫ v in Ioo 0 V, v ^ j * P₂.F n m v) := by
    have e2 : ∀ v : ℝ, q.eval v * (P₁.F n m v - P₂.F n m v) =
        ∑ j ∈ Finset.range (q.natDegree + 1),
          q.coeff j * (v ^ j * P₁.F n m v - v ^ j * P₂.F n m v) := by
      intro v
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e2]
    refine (integral_finsetSum _ fun j _ => ?_).trans ?_
    · exact ((I1 j).sub (I2 j)).const_mul _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_sub (I1 j) (I2 j)]
  have e3 : ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j *
        ((∫ v in Ioo 0 V, v ^ j * P₁.F n m v) - ∫ v in Ioo 0 V, v ^ j * P₂.F n m v) =
      (n / (n + m) : ℝ) * ∫ y, ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j / (j + 1) * y ^ (j + 1) *
          (pmom hA hB₁ n m (j + 1) - pmom hA hB₂ n m (j + 1)) ∂ρ := by
    rw [integral_finsetSum _ fun j _ => ((Iρ (j + 1)).const_mul _).mul_const _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have m1 := P₁.moment_F hA hB₁ hn hm (Nat.succ_pos j) hV₁
    have m2 := P₂.moment_F hA hB₂ hn hm (Nat.succ_pos j) hV₂
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at m1 m2
    rw [m1, m2, integral_mul_const, integral_const_mul, hmom]
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + m ≠ 0 := by
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    push_cast
    field_simp
  rw [e1, e3]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [hY] with y hy
  have hl := P₁.lo_pos
  exact J_nonneg hA hB₁ hB₂ P₁ P₂ hle hn hm q hq hy.1
    ((mul_le_mul_of_nonneg_right hy.2 (by positivity)).trans hV)

theorem lower_mono {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (P₁ : Planar A B₁) (P₂ : Planar A B₂) (hle : (B₂ - B₁).PosSemidef)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    P₂.T (gLow (n / m) r) (lLow (n / m) r) ≤ P₁.T (gLow (n / m) r) (lLow (n / m) r) := by
  have hm' : (m : ℝ) ≠ 0 := by
    have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hv : 0 < r ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hr _
  have hcut : cut m (r ^ (-(m : ℝ))) = r := by
    unfold cut
    rw [← Real.rpow_mul hr.le]
    have h1 : -(m : ℝ) * -(1 / (m : ℝ)) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  obtain ⟨ρ, hρ, ⟨Y, -, hY⟩, hmom⟩ := exists_raney hn hm
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = max (max (r ^ (-(m : ℝ)) + 1) (P₁.lo ^ (n + m))⁻¹)
    (max (P₂.lo ^ (n + m))⁻¹ (Y * (P₁.lo ^ (n + m))⁻¹)) := ⟨_, rfl⟩
  have a1 : r ^ (-(m : ℝ)) + 1 ≤ V := by
    rw [hV]; exact (le_max_left _ _).trans (le_max_left _ _)
  have a2 : (P₁.lo ^ (n + m))⁻¹ ≤ V := by
    rw [hV]; exact (le_max_right _ _).trans (le_max_left _ _)
  have a3 : (P₂.lo ^ (n + m))⁻¹ ≤ V := by
    rw [hV]; exact (le_max_left _ _).trans (le_max_right _ _)
  have a4 : Y * (P₁.lo ^ (n + m))⁻¹ ≤ V := by
    rw [hV]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hD : IntegrableOn (fun v => P₁.F n m v - P₂.F n m v) (Ioo 0 V) :=
    (P₁.integrable_F hn hm V).sub (P₂.integrable_F hn hm V)
  have h := nonneg_of_test hD
    (fun χ hc h0 => cont_test hD
      (poly_test hA hB₁ hB₂ P₁ P₂ hle hn hm hρ hY hmom a2 a3 a4) hc h0)
    hv (by linarith) ((P₁.right_cont_F hn hm hv).sub (P₂.right_cont_F hn hm hv))
  have h' : 0 ≤ P₁.F n m (r ^ (-(m : ℝ))) - P₂.F n m (r ^ (-(m : ℝ))) := h
  unfold Planar.F at h'
  rw [hcut] at h'
  linarith

end M14
