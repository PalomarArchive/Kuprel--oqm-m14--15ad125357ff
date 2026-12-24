module

public import M14.GapB

/-! # The evenly spread inequality -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem evenly_spread {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((sand a (n / m) B) ^ m).trace.re ≤ wordMean n m (dpow a 1) B := by
  rcases hm.eq_or_lt with rfl | hm2
  · refine le_of_eq ?_
    rw [wordMean_one, gap_dpow_one_pow, pow_one, Nat.cast_one, div_one]
    unfold sand
    rw [trace_mul_cycle, gap_dpow_mul ha, add_halves]
  have hn2 : 2 ≤ n := le_trans hm2 hmn
  obtain ⟨P⟩ := exists_planar (gap_dpow_posDef ha 1) hB
  have hc : ∀ i, 0 < (sand_herm a (n / m) hB.isHermitian).eigenvalues i :=
    (sand_posDef ha (n / m) hB).eigenvalues_pos
  have hlev := fun (r : ℝ) (hr : 0 < r) => gap_level ha hB hm hmn P hr
  rw [← sum_eigenvalues_pow (sand_herm a (n / m) hB.isHermitian) m]
  set c := (sand_herm a (n / m) hB.isHermitian).eigenvalues
  have hhi : 0 < P.hi := P.lo_pos.trans_le P.lo_le
  have hhi' : 0 < P.hi ^ ((n : ℝ) / m) * P.hi := mul_pos (Real.rpow_pos_of_pos hhi _) hhi
  set R := P.hi ^ ((n : ℝ) / m) * P.hi + ∑ i, c i with hR
  have hR1 : P.hi ^ ((n : ℝ) / m) * P.hi ≤ R :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hc i).le)
  have hR2 : ∀ i, (1 : ℝ) ^ ((n : ℝ) / m) * c i ≤ R := fun i => by
    rw [Real.one_rpow, one_mul]
    have := Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
    linarith
  obtain ⟨h1, h2⟩ :=
    P.gap_integral_T_up (gap_dpow_posDef ha 1).isHermitian hB.isHermitian hm2 hn2 hmn hR1
  have h3 : ∀ i, IntegrableOn (fun r => r ^ (m - 1) * gUp (n / m) r (1, c i)) (Ioo 0 R) :=
    fun i => gap_integrable_up hm2 one_pos (hc i) (hR2 i)
  have h4 : ∫ r in Ioo 0 R, ∑ i, r ^ (m - 1) * gUp (n / m) r (1, c i) =
      (∑ i, c i ^ m) / ((m : ℝ) ^ 2 * (m - 1)) := by
    rw [integral_finsetSum _ fun i _ => h3 i, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_up hm2 one_pos (hc i) (hR2 i), one_pow, one_mul]
  have h5 : ∫ r in Ioo 0 R, ∑ i, r ^ (m - 1) * gUp (n / m) r (1, c i) ≤
      ∫ r in Ioo 0 R, r ^ (m - 1) * P.T (gUp (n / m) r) (lUp (n / m) r) := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => h3 i) h1 measurableSet_Ioo
      fun r hr => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hlev r hr.1) (pow_nonneg hr.1.le _)
  rw [h4, h2] at h5
  exact (div_le_div_iff_of_pos_right (gap_mul_sub_one_pos hm2)).1 h5

end M14
