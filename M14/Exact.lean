module

public import M14.Monomial
public import M14.Test
public import M14.ExactA

/-! # The planar functional of `psi (a ^ p * b / r)` -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The diagonal matrix of the powers `a i ^ s`. -/
def dpow (a : Fin d → ℝ) (s : ℝ) : Mat (Fin d) := diagonal fun i => ((a i ^ s : ℝ) : ℂ)

/-- `A ^ (p / 2) * B * A ^ (p / 2)` for `A = diagonal a`. -/
def sand (a : Fin d → ℝ) (p : ℝ) (B : Mat (Fin d)) : Mat (Fin d) :=
  dpow a (p / 2) * B * dpow a (p / 2)

theorem exact_dpow_herm (a : Fin d → ℝ) (s : ℝ) : (dpow a s).IsHermitian := by
  unfold dpow Matrix.IsHermitian
  rw [diagonal_conjTranspose]
  congr 1
  ext i
  simp

theorem sand_herm (a : Fin d → ℝ) (p : ℝ) {B : Mat (Fin d)} (hB : B.IsHermitian) :
    (sand a p B).IsHermitian := by
  have h : (dpow a (p / 2))ᴴ = dpow a (p / 2) := by
    unfold dpow
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  unfold sand Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, h, hB.eq, Matrix.mul_assoc]

theorem exact_dpow_posDef {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s : ℝ) : (dpow a s).PosDef := by
  unfold dpow
  rw [posDef_diagonal_iff]
  intro i
  exact_mod_cast Real.rpow_pos_of_pos (ha i) s

theorem sand_posDef {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) {B : Mat (Fin d)}
    (hB : B.PosDef) : (sand a p B).PosDef := by
  have h := hB.conjTranspose_mul_mul_same (B := dpow a (p / 2))
    (Matrix.mulVec_injective_of_isUnit (exact_dpow_posDef ha (p / 2)).isUnit)
  rwa [(exact_dpow_herm a (p / 2)).eq] at h

theorem det_dpow (a : Fin d → ℝ) (s : ℝ) : (dpow a s).det = ((∏ i, a i ^ s : ℝ) : ℂ) := by
  unfold dpow
  rw [det_diagonal, Complex.ofReal_prod]

theorem log_prod_rpow {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s : ℝ) :
    Real.log (∏ i, a i ^ s) = s * ∑ i, Real.log (a i) := by
  rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (ha i) s).ne', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (ha i) s

theorem log_det_sand {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) {B : Mat (Fin d)}
    (hB : B.PosDef) :
    Real.log (sand a p B).det.re = p * ∑ i, Real.log (a i) + Real.log B.det.re := by
  have hb : 0 < B.det.re := (Complex.pos_iff.mp hB.det_pos).1
  have hq : 0 < ∏ i, a i ^ (p / 2) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _
  have e : (sand a p B).det.re = (∏ i, a i ^ (p / 2)) * (B.det.re * ∏ i, a i ^ (p / 2)) := by
    unfold sand
    rw [det_mul, det_mul, det_dpow, mul_assoc, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  rw [e, Real.log_mul hq.ne' (mul_pos hb hq).ne', Real.log_mul hb.ne' hq.ne', log_prod_rpow ha]
  ring

theorem trace_sand {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) (B : Mat (Fin d)) :
    (sand a p B).trace.re = ∑ i, a i ^ p * (B i i).re := by
  unfold sand dpow
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, mul_diagonal, diagonal_mul, Complex.re_mul_ofReal,
    Complex.re_ofReal_mul]
  have : a i ^ p = a i ^ (p / 2) * a i ^ (p / 2) := by
    rw [← Real.rpow_add (ha i)]
    congr 1
    ring
  rw [this]
  ring

/-- The functional of the logarithm of a wave. -/
theorem Planar.T_log {A B : Mat (Fin d)} (P : Planar A B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s + t) (hH : (pencil A B s t).PosDef) :
    P.T (fun x => Real.log (s * x.1 + t * x.2))
      (fun x => (s ^ 2 + t ^ 2) * -((s * x.1 + t * x.2) ^ 2)⁻¹) =
        Real.log (pencil A B s t).det.re := by
  rw [← sum_log_eigenvalues hH hH.isHermitian]
  refine P.wave s t hs ht hst Real.log (fun v => v⁻¹) (fun v => -(v ^ 2)⁻¹)
    (fun v hv => Real.hasDerivAt_log hv.ne') (fun v hv => hasDerivAt_inv hv.ne') ?_ _
  exact ((continuousOn_id.pow 2).inv₀ fun v hv => pow_ne_zero 2 (ne_of_gt hv)).neg

theorem Planar.T_psi {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    (P : Planar (dpow a 1) B) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    P.T (fun x => psi (x.1 ^ p * x.2 / r)) (lap p r) =
      ∑ i, psi ((sand_herm a p hB.isHermitian).eigenvalues i / r) := by
  have hbox : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, 0 < x.1 ∧ 0 < x.2 := fun x hx =>
    ⟨P.lo_pos.trans_le hx.1.1, P.lo_pos.trans_le hx.2.1⟩
  have pa : pencil (dpow a 1) B 1 0 = dpow a 1 := by simp [pencil]
  have pb : pencil (dpow a 1) B 0 1 = B := by simp [pencil]
  have t1 := P.T_log (s := 1) (t := 0) (by norm_num) (by norm_num) (by norm_num)
    (by rw [pa]; exact exact_dpow_posDef ha 1)
  have t2 := P.T_log (s := 0) (t := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rw [pb]; exact hB)
  rw [pa, det_dpow, Complex.ofReal_re, log_prod_rpow ha] at t1
  rw [pb] at t2
  have hc2 : ContinuousOn (fun v : ℝ => p * ((p - 1) * v ^ (p - 1 - 1))) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun v hv => Or.inl (ne_of_gt hv)))
  have t3 := P.T_line (exact_dpow_herm a 1) hB.isHermitian (a := a) (by simp [dpow])
    (f := fun v => v ^ p) (f₁ := fun v => p * v ^ (p - 1))
    (f₂ := fun v => p * ((p - 1) * v ^ (p - 1 - 1)))
    (fun v hv => Real.hasDerivAt_rpow_const (Or.inl hv.ne'))
    (fun v hv => (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul p) hc2
  rw [← trace_sand ha p B] at t3
  have i3 : Integrable (fun x : ℝ × ℝ => p * ((p - 1) * x.1 ^ (p - 1 - 1)) * x.2) P.mu :=
    P.integrable_of_contOn_box
      ((hc2.comp continuousOn_fst fun x hx => (hbox x hx).1).mul continuousOn_snd)
  have ilog : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 0 < s + t → Integrable
      (fun x : ℝ × ℝ => (s ^ 2 + t ^ 2) * -((s * x.1 + t * x.2) ^ 2)⁻¹) P.mu := by
    intro s t hs ht hst
    refine P.integrable_of_contOn_box (continuousOn_const.mul (ContinuousOn.neg (ContinuousOn.inv₀
      (Continuous.continuousOn (by fun_prop)) fun x hx => ?_)))
    have hx := hbox x hx
    have : 0 < s * x.1 + t * x.2 := by
      rcases hs.eq_or_lt with h | h
      · have : 0 < t := by linarith
        have := mul_pos this hx.2
        have := mul_nonneg hs hx.1.le
        linarith
      · have := mul_pos h hx.1
        have := mul_nonneg ht hx.2.le
        linarith
    positivity
  rw [P.T_comb r⁻¹ (-p) (-1) (Real.log r - 1) i3
    (ilog 1 0 (by norm_num) (by norm_num) (by norm_num))
    (ilog 0 1 (by norm_num) (by norm_num) (by norm_num))
    (g1 := fun x => x.1 ^ p * x.2) (g2 := fun x => Real.log (1 * x.1 + 0 * x.2))
    (g3 := fun x => Real.log (0 * x.1 + 1 * x.2)) ?_ ?_, t1, t2, t3]
  · have hS := sand_posDef ha p hB
    have hpos := fun i => hS.eigenvalues_pos i
    have e1 := sum_log_eigenvalues hS (sand_herm a p hB.isHermitian)
    have e2 := sum_eigenvalues_pow (sand_herm a p hB.isHermitian) 1
    simp only [pow_one] at e2
    rw [log_det_sand ha p hB] at e1
    have e3 : ∀ i, psi ((sand_herm a p hB.isHermitian).eigenvalues i / r) =
        r⁻¹ * (sand_herm a p hB.isHermitian).eigenvalues i -
          Real.log ((sand_herm a p hB.isHermitian).eigenvalues i) + (Real.log r - 1) := by
      intro i
      unfold psi
      rw [Real.log_div (hpos i).ne' hr.ne']
      ring
    rw [Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, e1, e2]
    simp
    ring
  · intro x hx
    obtain ⟨h1, h2⟩ := hbox x hx
    have hp := Real.rpow_pos_of_pos h1 p
    unfold psi
    rw [Real.log_div (mul_pos hp h2).ne' hr.ne', Real.log_mul hp.ne' h2.ne', Real.log_rpow h1]
    simp only [one_mul, zero_mul, add_zero, zero_add]
    ring
  · intro x _
    have e : p - 1 - 1 = p - 2 := by ring
    unfold lap
    simp only [one_mul, zero_mul, add_zero, zero_add, e]
    ring

end M14
