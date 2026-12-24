module

public import M14.MomentsA
public import M14.MomentsB

/-! # The moments of the lower piece -/

open Matrix MeasureTheory Set Filter Topology
open scoped Nat

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The lower piece at the cut `v ^ (-1/m)`. -/
def Planar.F {A B : Mat (Fin d)} (P : Planar A B) (n m : ℕ) (v : ℝ) : ℝ :=
  P.T (gLow (n / m) (cut m v)) (lLow (n / m) (cut m v))

theorem Planar.integrable_F {A B : Mat (Fin d)} (P : Planar A B) {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) (V : ℝ) : IntegrableOn (P.F n m) (Ioo 0 V) := by
  have := P.fin
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have h1 : ∀ i, IntegrableOn (fun v => gLow (n / m) (cut m v) (P.pt i)) (Ioo 0 V) := fun i => by
    simpa using integrable_low (k := 1) (V := V) hn hm le_rfl (p1 i) (p2 i)
  have h2 := (P.integrable_lLow_prod (p := n / m) (by positivity) m 1 V).integral_prod_left
  simp only [Function.uncurry, Nat.sub_self, pow_zero, one_mul] at h2
  exact (integrable_finsetSum _ fun i _ => h1 i).add h2

theorem Planar.right_cont_F {A B : Mat (Fin d)} (P : Planar A B) {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {v : ℝ} (hv : 0 < v) : ContinuousWithinAt (P.F n m) (Ici v) v := by
  have := P.fin
  have _ := hn
  have _ := hm
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have hp : (0 : ℝ) ≤ n / m := by positivity
  refine ContinuousWithinAt.add ?_ ?_
  · exact tendsto_finsetSum _ fun i _ => right_cont_gLow _ m hv (p1 i) (p2 i)
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (|(n / m : ℝ) * (n / m - 1)| + n / m + 1) / P.lo ^ 2) ?_ ?_
      (integrable_const _) (ae_of_all _ fun x => right_cont_lLow _ m hv x)
    · exact Eventually.of_forall fun w =>
        ((measurable_lLow _ m).comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [P.supp] with x hx
      exact lLow_bound hp P.lo_pos (cut_pos m (hv.trans_le hw)) hx.1.1 hx.2.1

/-- The `k`-th pencil moment. -/
def pmom {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (n m k : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (n * k - 1) *
    ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ ((n + m) * k))⁻¹

theorem Planar.moment_F {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) {V : ℝ}
    (hV : (P.lo ^ (n + m))⁻¹ ≤ V) :
    ∫ v in Ioo 0 V, v ^ (k - 1) * P.F n m v =
      (n / ((n + m) * k) : ℝ) * ((((n + m) * k).choose (n * k) : ℝ) / (m * k + 1)) *
        pmom hA hB n m k := by
  have := P.fin
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have hX : ∀ x : ℝ × ℝ, x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi → (x.1 ^ n * x.2 ^ m)⁻¹ ≤ V := by
    intro x hx
    have hlo := P.lo_pos
    have h1 : P.lo ≤ x.1 := hx.1.1
    have h2 : P.lo ≤ x.2 := hx.2.1
    have h3 : 0 < x.1 := hlo.trans_le h1
    refine le_trans ?_ hV
    rw [pow_add]
    gcongr
  have hK := P.integrable_lLow_prod (p := n / m) (by positivity) m k V
  have hs : ∀ i, IntegrableOn (fun v => v ^ (k - 1) * gLow (n / m) (cut m v) (P.pt i))
      (Ioo 0 V) := fun i => integrable_low hn hm hk (p1 i) (p2 i)
  have hK' : IntegrableOn (fun v => ∫ x, v ^ (k - 1) * lLow (n / m) (cut m v) x ∂P.mu)
      (Ioo 0 V) := hK.integral_prod_left
  have e1 : ∀ v, v ^ (k - 1) * P.F n m v =
      ∑ i, v ^ (k - 1) * gLow (n / m) (cut m v) (P.pt i) +
        ∫ x, v ^ (k - 1) * lLow (n / m) (cut m v) x ∂P.mu := by
    intro v
    unfold Planar.F Planar.T
    rw [mul_add, Finset.mul_sum, integral_const_mul]
  have e2 : ∫ v in Ioo 0 V, v ^ (k - 1) * P.F n m v =
      (1 / (m * k ^ 2 * (m * k + 1)) : ℝ) *
      (∑ i, ((P.pt i).1 ^ (n * k) * (P.pt i).2 ^ (m * k))⁻¹ +
        ∫ x, (x.1 ^ (n * k) * x.2 ^ (m * k))⁻¹ * (((n * k : ℕ) : ℝ) * ((n * k : ℕ) + 1) / x.1 ^ 2 +
          ((m * k : ℕ) : ℝ) * ((m * k : ℕ) + 1) / x.2 ^ 2) ∂P.mu) := by
    simp only [e1]
    rw [integral_add (integrable_finsetSum _ fun i _ => hs i) hK',
      integral_finsetSum _ fun i _ => hs i, mul_add, Finset.mul_sum, ← integral_const_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_div_mul_eq_div]
      exact integral_low hn hm hk (p1 i) (p2 i) (hX _ (P.pt_mem i))
    · rw [integral_integral_swap hK]
      refine integral_congr_ae ?_
      filter_upwards [P.supp] with x hx
      refine (integral_low_lap hn hm hk (P.lo_pos.trans_le hx.1.1) (P.lo_pos.trans_le hx.2.1)
        (hX x hx)).trans ?_
      push_cast
      ring
  have e3 : pmom hA hB n m k = _ :=
    (by unfold pmom; rw [add_mul n m k] : pmom hA hB n m k = _).trans
      (P.pencil_moment hA hB (Nat.mul_pos hn hk) (Nat.mul_pos hm hk))
  rw [e2, e3, ← mul_assoc, moment_const hn hm hk]

end M14
