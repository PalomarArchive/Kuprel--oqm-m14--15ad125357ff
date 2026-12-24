module

public import M14.Beta
public import M14.Spec

/-! # The pencil moment through the planar measure -/

open Matrix MeasureTheory Set
open scoped Nat

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem hasDerivAt_inv_pow (N : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v : ℝ => (v ^ N)⁻¹) (-(N : ℝ) * (v ^ (N + 1))⁻¹) v := by
  have h := (hasDerivAt_pow N v).inv (pow_pos hv N).ne'
  refine h.congr_deriv ?_
  cases N with
  | zero => simp
  | succ N =>
    have : v ≠ 0 := hv.ne'
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

/-- The integrand of the Laplacian part. -/
def lapKer (j l : ℕ) (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  t ^ (j - 1) * ((t ^ 2 + 1) * ((j + l) * (j + l + 1) * ((t * x.1 + x.2) ^ (j + l + 2))⁻¹))

theorem Planar.integrable_lapKer {A B : Mat (Fin d)} (P : Planar A B) {j l : ℕ} (hj : 1 ≤ j)
    (hl : 1 ≤ l) :
    Integrable (Function.uncurry (lapKer j l)) (P.mu.prod (volume.restrict (Ioi 0))) := by
  have := P.fin
  have hm : Measurable (Function.uncurry (lapKer j l)) := by
    unfold lapKer Function.uncurry
    fun_prop
  have hg := (integrable_beta_lap hj hl P.lo_pos P.lo_pos).comp_snd P.mu
  refine hg.mono' hm.aestronglyMeasurable ?_
  have a1 : ∀ᵐ z ∂(P.mu.prod (volume.restrict (Ioi (0 : ℝ)))), z.2 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have a2 : ∀ᵐ z ∂(P.mu.prod (volume.restrict (Ioi (0 : ℝ)))),
      z.1 ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi := Measure.quasiMeasurePreserving_fst.ae P.supp
  filter_upwards [a1, a2] with z h1 h2
  have ht : 0 < z.2 := h1
  have hlo := P.lo_pos
  have h3 : P.lo ≤ z.1.1 := h2.1.1
  have h4 : P.lo ≤ z.1.2 := h2.2.1
  have h5 : 0 < z.1.1 := hlo.trans_le h3
  have h6 : 0 < z.1.2 := hlo.trans_le h4
  have h7 : 0 < z.2 * P.lo + P.lo := by positivity
  unfold lapKer Function.uncurry
  rw [Real.norm_of_nonneg (by positivity)]
  dsimp only
  gcongr

/-- The pencil moment is the planar functional of `(a ^ j * b ^ l)⁻¹`, up to a constant. -/
theorem Planar.pencil_moment {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    ∫ t in Ioi (0 : ℝ), t ^ (j - 1) *
      ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ (j + l))⁻¹ =
    ((j - 1)! * (l - 1)! / (j + l - 1)! : ℝ) *
      (∑ i, ((P.pt i).1 ^ j * (P.pt i).2 ^ l)⁻¹ +
        ∫ x, (x.1 ^ j * x.2 ^ l)⁻¹ * (j * (j + 1) / x.1 ^ 2 + l * (l + 1) / x.2 ^ 2) ∂P.mu) := by
  have := P.fin
  have hK := P.integrable_lapKer hj hl
  have hK' : Integrable (fun t => ∫ x, lapKer j l x t ∂P.mu) (volume.restrict (Ioi 0)) :=
    hK.integral_prod_right
  have p1 : ∀ i, 0 < (P.pt i).1 := fun i => P.lo_pos.trans_le (P.pt_mem i).1.1
  have p2 : ∀ i, 0 < (P.pt i).2 := fun i => P.lo_pos.trans_le (P.pt_mem i).2.1
  have e1 : ∀ t ∈ Ioi (0 : ℝ), t ^ (j - 1) *
      ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ (j + l))⁻¹ =
      ∑ i, t ^ (j - 1) * ((t * (P.pt i).1 + (P.pt i).2) ^ (j + l))⁻¹ +
        ∫ x, lapKer j l x t ∂P.mu := by
    intro t ht
    have ht' : 0 < t := ht
    have hw := P.wave t 1 ht'.le zero_le_one (by linarith) (fun v => (v ^ (j + l))⁻¹)
      (fun v => -((j + l : ℕ) : ℝ) * (v ^ (j + l + 1))⁻¹)
      (fun v => ((j : ℝ) + l) * (j + l + 1) * (v ^ (j + l + 2))⁻¹)
      (fun v hv => hasDerivAt_inv_pow _ hv)
      (fun v hv => ((hasDerivAt_inv_pow (j + l + 1) hv).const_mul _).congr_deriv (by
        push_cast; ring))
      (continuousOn_const.mul ((continuousOn_pow _).inv₀ fun v hv => (pow_pos hv _).ne'))
      (pencil_herm hA hB t 1)
    rw [← hw, mul_add, Finset.mul_sum, ← integral_const_mul]
    simp only [one_mul, one_pow, lapKer]
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_add
    (integrable_finsetSum _ fun i _ => integrable_beta hj hl (p1 i) (p2 i))
    hK',
    integral_finsetSum _ fun i _ => integrable_beta hj hl (p1 i) (p2 i), mul_add,
    Finset.mul_sum, ← integral_const_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => integral_beta hj hl (p1 i) (p2 i)
  · rw [← integral_integral_swap hK]
    refine integral_congr_ae ?_
    filter_upwards [P.supp] with x hx
    exact integral_beta_lap hj hl (P.lo_pos.trans_le hx.1.1) (P.lo_pos.trans_le hx.2.1)

/-- The constant of `moment_F`. -/
theorem moment_const {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (n / ((n + m) * k) : ℝ) * ((((n + m) * k).choose (n * k) : ℝ) / (m * k + 1)) *
      ((n * k - 1)! * (m * k - 1)! / (n * k + m * k - 1)! : ℝ) =
      1 / (m * k ^ 2 * (m * k + 1)) := by
  have hnk : 1 ≤ n * k := Nat.mul_pos hn hk
  have hmk : 1 ≤ m * k := Nat.mul_pos hm hk
  have c1 := Nat.add_choose_mul_factorial_mul_factorial (n * k) (m * k)
  rw [← Nat.mul_factorial_pred (n := n * k) (by omega),
    ← Nat.mul_factorial_pred (n := m * k) (by omega),
    ← Nat.mul_factorial_pred (n := n * k + m * k) (by omega)] at c1
  have c2 := congrArg (Nat.cast : ℕ → ℝ) c1
  push_cast at c2
  rw [add_mul n m k, Nat.choose_symm_add]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have f0 : (0 : ℝ) < (n * k + m * k - 1)! := by exact_mod_cast Nat.factorial_pos _
  have s0 : (0 : ℝ) < n + m := by positivity
  field_simp
  field_simp at c2
  nlinarith [c2]

end M14
