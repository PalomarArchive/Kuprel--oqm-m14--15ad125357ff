module

public import M14.GapA

/-! # Integration of the upper piece over the level `r` -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem gap_mul_sub_one_pos {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < (m : ℝ) ^ 2 * (m - 1) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  positivity

theorem gap_integrable_up {n m : ℕ} (hm : 2 ≤ m) {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : a ^ ((n : ℝ) / m) * b ≤ R) :
    IntegrableOn (fun r => r ^ (m - 1) * gUp (n / m) r (a, b)) (Ioo 0 R) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_up hm ha hb hR]
  have := gap_mul_sub_one_pos hm
  positivity

/-- The Laplacian of `x.1 ^ n * x.2 ^ m`. -/
def gap_monLap (n m : ℕ) (x : ℝ × ℝ) : ℝ :=
  n * (n - 1) * x.1 ^ (n - 2) * x.2 ^ m + m * (m - 1) * x.1 ^ n * x.2 ^ (m - 2)

theorem gap_monLap_pos {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {x : ℝ × ℝ} (h1 : 0 < x.1)
    (h2 : 0 < x.2) : 0 < gap_monLap n m x := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h4 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold gap_monLap
  positivity

theorem gap_integrable_up_lap {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {x : ℝ × ℝ} {R : ℝ}
    (h1 : 0 < x.1) (h2 : 0 < x.2) (hR : x.1 ^ ((n : ℝ) / m) * x.2 ≤ R) :
    IntegrableOn (fun r => r ^ (m - 1) * lUp (n / m) r x) (Ioo 0 R) := by
  refine Integrable.of_integral_ne_zero ?_
  have h := integral_up_lap hm hn h1 h2 hR
  rw [Prod.mk.eta] at h
  rw [h]
  exact (div_pos (gap_monLap_pos hm hn h1 h2) (gap_mul_sub_one_pos hm)).ne'

theorem gap_measurable_up_lap (m : ℕ) (p : ℝ) :
    Measurable fun q : ℝ × (ℝ × ℝ) => q.1 ^ (m - 1) * lUp p q.1 q.2 := by
  unfold lUp lap
  refine Measurable.mul (by fun_prop) (Measurable.ite ?_ measurable_const (by fun_prop))
  exact measurableSet_lt (by fun_prop) measurable_fst

section box

variable {A B : Mat (Fin d)}

theorem Planar.gap_box_le (P : Planar A B) {p : ℝ} (hp : 0 ≤ p) {x : ℝ × ℝ}
    (hx : x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi) : x.1 ^ p * x.2 ≤ P.hi ^ p * P.hi := by
  have h := P.gap_box_pos hx
  exact mul_le_mul (Real.rpow_le_rpow h.1.le hx.1.2 hp) hx.2.2 h.2.le
    (Real.rpow_nonneg (h.1.le.trans hx.1.2) _)

theorem Planar.gap_integrable_prod (P : Planar A B) {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≤ n) {R : ℝ} (hR : P.hi ^ ((n : ℝ) / m) * P.hi ≤ R) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => q.1 ^ (m - 1) * lUp (n / m) q.1 q.2)
      ((volume.restrict (Ioo 0 R)).prod P.mu) := by
  have := P.fin
  have hp0 : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
  have hp : (1 : ℝ) ≤ (n : ℝ) / m := by
    rw [one_le_div (by exact_mod_cast (by omega : 0 < m))]
    exact_mod_cast hmn
  rw [integrable_prod_iff' (gap_measurable_up_lap m _).aestronglyMeasurable]
  constructor
  · filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    exact gap_integrable_up_lap hm hn h.1 h.2 ((P.gap_box_le hp0 hx).trans hR)
  · have h1 : Integrable (fun x => gap_monLap n m x / ((m : ℝ) ^ 2 * (m - 1))) P.mu := by
      refine P.gap_integrable_box (Continuous.continuousOn ?_)
      unfold gap_monLap
      fun_prop
    refine h1.congr ?_
    filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    have h2 := integral_up_lap hm hn h.1 h.2 ((P.gap_box_le hp0 hx).trans hR)
    rw [Prod.mk.eta] at h2
    refine h2.symm.trans (setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _)
      (gap_lUp_nonneg hp hr.1 h.1 h.2))).symm

/-- The integral over the level of the functional of the upper piece. -/
theorem Planar.gap_integral_T_up (P : Planar A B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≤ n) {R : ℝ} (hR : P.hi ^ ((n : ℝ) / m) * P.hi ≤ R) :
    IntegrableOn (fun r => r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r)) (Ioo 0 R) ∧
    ∫ r in Ioo 0 R, r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r) =
      wordMean n m A B / ((m : ℝ) ^ 2 * (m - 1)) := by
  have := P.fin
  have hp0 : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
  have hprod := P.gap_integrable_prod hm hn hmn hR
  have h1 : (fun r => r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r)) = fun r =>
      ∑ j, r ^ (m - 1) * gUp (n / m) r (P.pt j) +
        ∫ x, r ^ (m - 1) * lUp (n / m) r x ∂P.mu := by
    funext r
    unfold Planar.T
    rw [mul_add, Finset.mul_sum, integral_const_mul]
  have h2 : ∀ j, IntegrableOn (fun r => r ^ (m - 1) * gUp (n / m) r (P.pt j)) (Ioo 0 R) :=
    fun j => by
      have h := P.gap_box_pos (P.pt_mem j)
      exact gap_integrable_up hm h.1 h.2 ((P.gap_box_le hp0 (P.pt_mem j)).trans hR)
  have h3 : IntegrableOn (fun r => ∑ j, r ^ (m - 1) * gUp (n / m) r (P.pt j)) (Ioo 0 R) :=
    integrable_finsetSum _ fun j _ => h2 j
  have h4 : IntegrableOn (fun r => ∫ x, r ^ (m - 1) * lUp (n / m) r x ∂P.mu) (Ioo 0 R) :=
    hprod.integral_prod_left
  rw [h1]
  refine ⟨h3.add h4, ?_⟩
  rw [integral_add h3 h4, integral_finsetSum _ fun j _ => h2 j, integral_integral_swap hprod,
    ← P.T_monomial hA hB n m]
  unfold Planar.T
  rw [add_div, Finset.sum_div, ← integral_div]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h := P.gap_box_pos (P.pt_mem j)
    exact integral_up hm h.1 h.2 ((P.gap_box_le hp0 (P.pt_mem j)).trans hR)
  · refine integral_congr_ae ?_
    filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    exact integral_up_lap hm hn h.1 h.2 ((P.gap_box_le hp0 hx).trans hR)

end box

end M14
