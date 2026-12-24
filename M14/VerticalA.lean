module

public import M14.Marginal

/-! # Helpers for `Vertical`: the support of the defect and a one-variable integral -/

open Matrix MeasureTheory Set

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The squared length of a nonzero vector is positive. -/
theorem vert_sq_pos {x : Fin d → ℂ} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re := by
  open scoped ComplexOrder in
  have h : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  exact (Complex.pos_iff.1 h).1

/-- A zero of the form of `A + i B - z` gives the real and the imaginary part of `z`. -/
theorem vert_form_zero {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ}
    {x : Fin d → ℂ}
    (h : star x ⬝ᵥ (A + Complex.I • B - z • (1 : Mat (Fin d))) *ᵥ x = 0) :
    (star x ⬝ᵥ A *ᵥ x).re = z.re * (star x ⬝ᵥ x).re ∧
      (star x ⬝ᵥ B *ᵥ x).re = z.im * (star x ⬝ᵥ x).re := by
  have a : (star x ⬝ᵥ A *ᵥ x).im = 0 := hA.im_star_dotProduct_mulVec_self x
  have b : (star x ⬝ᵥ B *ᵥ x).im = 0 := hB.im_star_dotProduct_mulVec_self x
  have c : (star x ⬝ᵥ x).im = 0 := by
    have := (Matrix.isHermitian_one (n := Fin d) (α := ℂ)).im_star_dotProduct_mulVec_self x
    rwa [one_mulVec] at this
  rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im,
    a, b, c] at h1 h2
  constructor <;> linarith

/-- If the form of `A + i B - z` has a zero then `z` lies in the box of the forms. -/
theorem vert_box_of_form_zero {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ}
    {x : Fin d → ℂ} (hx : x ≠ 0)
    (h : star x ⬝ᵥ (A + Complex.I • B - z • (1 : Mat (Fin d))) *ᵥ x = 0) :
    (∀ lo hi : ℝ, FormIn A lo hi → z.re ∈ Icc lo hi) ∧
      (∀ lo hi : ℝ, FormIn B lo hi → z.im ∈ Icc lo hi) := by
  obtain ⟨h1, h2⟩ := vert_form_zero hA hB h
  have hp := vert_sq_pos hx
  constructor
  · intro lo hi hf
    have := hf x
    rw [h1] at this
    exact ⟨le_of_mul_le_mul_right this.1 hp, le_of_mul_le_mul_right this.2 hp⟩
  · intro lo hi hf
    have := hf x
    rw [h2] at this
    exact ⟨le_of_mul_le_mul_right this.1 hp, le_of_mul_le_mul_right this.2 hp⟩

theorem kap_zero_im {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn B lo hi) {z : ℂ} (hz : z.im ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_eq_zero _ fun _ hx h0 => hz ((vert_box_of_form_zero hA hB hx h0).2 lo hi h)

theorem kap_zero_re {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn A lo hi) {z : ℂ} (hz : z.re ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_eq_zero _ fun _ hx h0 => hz ((vert_box_of_form_zero hA hB hx h0).1 lo hi h)

/-- Where `Z - z` is singular, `z` is a root of the characteristic polynomial. -/
theorem vert_mem_roots_iff (Z : Mat (Fin d)) (z : ℂ) :
    z ∈ Z.charpoly.roots ↔ (Z - z • (1 : Mat (Fin d))).det = 0 := by
  rw [Polynomial.mem_roots (charpoly_monic Z).ne_zero, Polynomial.IsRoot.def, eval_charpoly]
  have e : Matrix.scalar (Fin d) z - Z = -(Z - z • (1 : Mat (Fin d))) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, det_neg]
  simp

theorem roots_box {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lo hi lo' hi' : ℝ} (h : FormIn A lo hi) (h' : FormIn B lo' hi') {z : ℂ}
    (hz : z ∈ (A + Complex.I • B).charpoly.roots) :
    z.re ∈ Icc lo hi ∧ z.im ∈ Icc lo' hi' := by
  rw [vert_mem_roots_iff] at hz
  obtain ⟨x, hx, h0⟩ := exists_mulVec_eq_zero_iff.2 hz
  have := vert_box_of_form_zero hA hB hx (by rw [h0, dotProduct_zero])
  exact ⟨this.1 lo hi h, this.2 lo' hi' h'⟩

/-- The integral of `h₂` against `|β - b|`. -/
theorem vert_integral_abs {lo hi : ℝ} {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v ∈ Icc lo hi, HasDerivAt h (h₁ v) v) (hd₁ : ∀ v ∈ Icc lo hi, HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Icc lo hi)) {β : ℝ} (hβ : β ∈ Icc lo hi) :
    ∫ b in lo..hi, h₂ b * |β - b| =
      2 * h β - (h₁ hi + h₁ lo) * β + (h₁ hi * hi + h₁ lo * lo - h hi - h lo) := by
  have hc' : ContinuousOn (fun b => h₂ b * (β - b)) (Icc lo hi) :=
    hc.mul (by fun_prop)
  have hca : ContinuousOn (fun b => h₂ b * |β - b|) (Icc lo hi) :=
    hc.mul (by fun_prop)
  have s1 : Icc lo β ⊆ Icc lo hi := Icc_subset_Icc le_rfl hβ.2
  have s2 : Icc β hi ⊆ Icc lo hi := Icc_subset_Icc hβ.1 le_rfl
  have hD : ∀ v ∈ Icc lo hi,
      HasDerivAt (fun b => h₁ b * (β - b) + h b) (h₂ v * (β - v)) v := by
    intro v hv
    have := ((hd₁ v hv).mul ((hasDerivAt_id v).const_sub β)).add (hd v hv)
    exact this.congr_deriv (by simp only [id]; ring)
  have i1 : ∫ b in lo..β, h₂ b * |β - b| = h β - (h₁ lo * (β - lo) + h lo) := by
    have e : ∫ b in lo..β, h₂ b * |β - b| = ∫ b in lo..β, h₂ b * (β - b) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [uIcc_of_le hβ.1] at hb
      simp only [abs_of_nonneg (sub_nonneg.2 hb.2)]
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => h₁ b * (β - b) + h b)]
    · simp
    · intro v hv
      rw [uIcc_of_le hβ.1] at hv
      exact hD v (s1 hv)
    · exact (hc'.mono s1).intervalIntegrable_of_Icc hβ.1
  have i2 : ∫ b in β..hi, h₂ b * |β - b| = h β - (h₁ hi * (β - hi) + h hi) := by
    have e : ∫ b in β..hi, h₂ b * |β - b| = ∫ b in β..hi, -(h₂ b * (β - b)) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [uIcc_of_le hβ.2] at hb
      simp only [abs_of_nonpos (sub_nonpos.2 hb.1), mul_neg]
    rw [e, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => h₁ b * (β - b) + h b)]
    · simp
    · intro v hv
      rw [uIcc_of_le hβ.2] at hv
      exact hD v (s2 hv)
    · exact (hc'.mono s2).intervalIntegrable_of_Icc hβ.2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hca.mono s1).intervalIntegrable_of_Icc hβ.1)
    ((hca.mono s2).intervalIntegrable_of_Icc hβ.2), i1, i2]
  ring

/-- The same for a finite family of points. -/
theorem vert_integral_abs_sum {lo hi : ℝ} (hlo : lo ≤ hi) {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v ∈ Icc lo hi, HasDerivAt h (h₁ v) v) (hd₁ : ∀ v ∈ Icc lo hi, HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Icc lo hi)) (s : Multiset ℝ) (hs : ∀ β ∈ s, β ∈ Icc lo hi) :
    IntervalIntegrable (fun b => h₂ b * (s.map fun β => |β - b|).sum) volume lo hi ∧
    ∫ b in lo..hi, h₂ b * (s.map fun β => |β - b|).sum =
      2 * (s.map h).sum - (h₁ hi + h₁ lo) * s.sum +
        s.card * (h₁ hi * hi + h₁ lo * lo - h hi - h lo) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons β s ih =>
    obtain ⟨j, e⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
    have hβ := hs β (Multiset.mem_cons_self β s)
    have jβ : IntervalIntegrable (fun b => h₂ b * |β - b|) volume lo hi :=
      (hc.mul (by fun_prop)).intervalIntegrable_of_Icc hlo
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, mul_add]
    refine ⟨jβ.add j, ?_⟩
    rw [intervalIntegral.integral_add jβ j, e, vert_integral_abs hd hd₁ hc hβ]
    push_cast
    ring

end M14
