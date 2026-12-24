module

public import M14.LowerA

/-! # The pencil moments decrease as `B` grows -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem pencil_re (A B : Mat (Fin d)) (t : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ pencil A B t 1 *ᵥ x).re =
      t * (star x ⬝ᵥ A *ᵥ x).re + (star x ⬝ᵥ B *ᵥ x).re := by
  unfold pencil
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp

/-- The eigenvalues of the pencil are at least `(t + 1) lo`. -/
theorem le_ev {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (fA : FormIn A lo hi) (fB : FormIn B lo hi) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    t * lo + lo ≤ (pencil_herm hA hB t 1).eigenvalues i := by
  have h : FormIn (pencil A B t 1) (t * lo + lo) (t * hi + hi) := by
    intro x
    rw [pencil_re]
    have h1 := fA x
    have h2 := fB x
    have h3 := mul_le_mul_of_nonneg_left h1.1 ht
    have h4 := mul_le_mul_of_nonneg_left h1.2 ht
    constructor <;> linarith
  exact (h.eigenvalues_mem _ i).1

/-- The eigenvalues of the pencil grow with `B`. -/
theorem ev_mono {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (hle : (B₂ - B₁).PosSemidef) (t : ℝ) (i : Fin d) :
    (pencil_herm hA hB₁ t 1).eigenvalues i ≤ (pencil_herm hA hB₂ t 1).eigenvalues i := by
  have h := weyl (pencil_herm hA hB₁ t 1) (pencil_herm hA hB₂ t 1) (ε := 0) (fun x => by
    have h1 := (Complex.le_def.1 (hle.dotProduct_mulVec_nonneg x)).1
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, Complex.zero_re] at h1
    rw [pencil_re, pencil_re]
    linarith) i
  linarith

theorem integrable_pmom {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (hlo : 0 < lo) (fA : FormIn A lo hi) (fB : FormIn B lo hi) {n m k : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ => t ^ (n * k - 1) *
      ∑ i, (((pencil_herm hA hB t 1).eigenvalues i) ^ ((n + m) * k))⁻¹) (Ioi 0) := by
  simp only [Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  have h := integrable_beta (j := n * k) (k := m * k) (Nat.mul_pos hn hk) (Nat.mul_pos hm hk)
    hlo hlo
  have hpos : ∀ t : ℝ, 0 < t → 0 < (pencil_herm hA hB t 1).eigenvalues i := fun t ht =>
    lt_of_lt_of_le (by positivity) (le_ev hA hB fA fB ht.le i)
  refine Integrable.mono' h ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_id.pow _).mul
      (((continuous_eigenvalues hA hB 1 i).continuousOn.pow _).inv₀
        fun t ht => (pow_pos (hpos t ht) _).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h1 := hpos t ht'
    have h2 := le_ev hA hB fA fB ht'.le i
    rw [Real.norm_of_nonneg (by positivity), add_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 _)

theorem pow_split {t : ℝ} (ht : 0 < t) (x : ℝ) {n N j : ℕ} (hn : 1 ≤ n) :
    t ^ (n * (j + 1) - 1) * (x ^ (N * (j + 1)))⁻¹ = t⁻¹ * (t ^ n * (x ^ N)⁻¹) ^ (j + 1) := by
  have h1 : t ^ (n * (j + 1)) = t ^ (n * (j + 1) - 1) * t := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hn (Nat.succ_pos j))]
  rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, h1]
  field_simp

/-- The moment differences of the pencils, tested against the primitive of a nonnegative
polynomial. -/
theorem J_nonneg {A B₁ B₂ : Mat (Fin d)} (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hB₂ : B₂.IsHermitian) (P₁ : Planar A B₁) (P₂ : Planar A B₂) (hle : (B₂ - B₁).PosSemidef)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (q : Polynomial ℝ) {V : ℝ}
    (hq : ∀ x ∈ Icc 0 V, 0 ≤ q.eval x) {y : ℝ} (hy : 0 ≤ y)
    (hyV : y * (P₁.lo ^ (n + m))⁻¹ ≤ V) :
    0 ≤ ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) * y ^ (j + 1) *
      (pmom hA hB₁ n m (j + 1) - pmom hA hB₂ n m (j + 1)) := by
  have I1 := fun j : ℕ => integrable_pmom hA hB₁ P₁.lo_pos P₁.formA P₁.formB hn hm
    (k := j + 1) (Nat.succ_pos j)
  have I2 := fun j : ℕ => integrable_pmom hA hB₂ P₂.lo_pos P₂.formA P₂.formB hn hm
    (k := j + 1) (Nat.succ_pos j)
  have e : ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) * y ^ (j + 1) *
      (pmom hA hB₁ n m (j + 1) - pmom hA hB₂ n m (j + 1)) =
      ∫ t in Ioi (0 : ℝ), ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j / (j + 1) * y ^ (j + 1) * (t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹ -
          t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹) := by
    refine Eq.trans ?_ (integral_finsetSum _ fun j _ => ?_).symm
    swap
    · exact ((I1 j).sub (I2 j)).const_mul _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_sub (I1 j) (I2 j)]
    rfl
  rw [e]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have key : ∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j / (j + 1) * y ^ (j + 1) * (t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹ -
          t ^ (n * (j + 1) - 1) *
          ∑ i, (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ ((n + m) * (j + 1)))⁻¹) =
      ∑ i, t⁻¹ * (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) *
          (y * (t ^ n * (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ (n + m))⁻¹)) ^ (j + 1) -
        ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j / (j + 1) *
          (y * (t ^ n * (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ (n + m))⁻¹)) ^ (j + 1)) := by
    simp only [Finset.mul_sum, pow_split ht' _ hn, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow y, mul_pow y]
    ring
  rw [key]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.2 ht'.le) (sub_nonneg.2 ?_)
  have hl := P₁.lo_pos
  have h1 := le_ev hA hB₁ P₁.formA P₁.formB ht'.le i
  have h2 := ev_mono hA hB₁ hB₂ hle t i
  have h3 : 0 < t * P₁.lo + P₁.lo := by positivity
  have h4 := h3.trans_le h1
  have h5 := h4.trans_le h2
  have h6 : y * (t ^ n * (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ (n + m))⁻¹) ≤
      y * (t ^ n * (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ (n + m))⁻¹) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hy
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h4.le h2 _)
  have h7 : t ^ n * (((pencil_herm hA hB₁ t 1).eigenvalues i) ^ (n + m))⁻¹ ≤
      (P₁.lo ^ (n + m))⁻¹ := by
    have h8 : t ^ n * P₁.lo ^ (n + m) ≤ (pencil_herm hA hB₁ t 1).eigenvalues i ^ (n + m) := by
      calc t ^ n * P₁.lo ^ (n + m) ≤ (t + 1) ^ (n + m) * P₁.lo ^ (n + m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (pow_le_pow_left₀ ht'.le (by linarith) n).trans
              (pow_le_pow_right₀ (by linarith) (Nat.le_add_right n m))
        _ = (t * P₁.lo + P₁.lo) ^ (n + m) := by rw [← mul_pow]; ring
        _ ≤ _ := pow_le_pow_left₀ h3.le h1 _
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h9 := (mul_le_mul_of_nonneg_left h7 hy).trans hyV
  have h10 : 0 ≤ y * (t ^ n * (((pencil_herm hA hB₂ t 1).eigenvalues i) ^ (n + m))⁻¹) := by
    positivity
  exact prim_mono q hq ⟨h10, h6.trans h9⟩ ⟨h10.trans h6, h9⟩ h6

end M14
