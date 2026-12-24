module

public import M14.Marginal
public import M14.VerticalB

/-! # The Jensen defect integrates waves in the vertical direction -/

open Matrix MeasureTheory Set

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The Jensen defect is integrable over the plane. -/
theorem integrable_kap {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (kap (A + Complex.I • B)) := integrable_kap_plane hA hB

/-- The defect vanishes off the strip that contains the form of `B`. -/
theorem kap_eq_zero_of_im {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn B lo hi) {z : ℂ} (hz : z.im ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_zero_im hA hB h hz

theorem kap_eq_zero_of_re {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn A lo hi) {z : ℂ} (hz : z.re ∉ Icc lo hi) : kap (A + Complex.I • B) z = 0 :=
  kap_zero_re hA hB h hz

/-- The roots lie in the box. -/
theorem roots_mem {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi lo' hi' : ℝ}
    (h : FormIn A lo hi) (h' : FormIn B lo' hi') {z : ℂ}
    (hz : z ∈ (A + Complex.I • B).charpoly.roots) : z.re ∈ Icc lo hi ∧ z.im ∈ Icc lo' hi' :=
  roots_box hA hB h h' hz

theorem integral_vertical {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (hlo : lo ≤ hi) (hf : FormIn B lo hi) {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v ∈ Icc lo hi, HasDerivAt h (h₁ v) v) (hd₁ : ∀ v ∈ Icc lo hi, HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Icc lo hi)) :
    ∫ z : ℂ, kap (A + Complex.I • B) z * h₂ z.im =
      2 * Real.pi * (∑ i, h (hB.eigenvalues i) -
        ((A + Complex.I • B).charpoly.roots.map fun z => h z.im).sum) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hH : Continuous (IccExtend hlo ((Icc lo hi).domRestrict h₂)) :=
    (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'
  have hHe : ∀ b ∈ Icc lo hi, IccExtend hlo ((Icc lo hi).domRestrict h₂) b = h₂ b := fun b hb =>
    IccExtend_of_mem hlo _ hb
  have e1 : ∫ z : ℂ, kap (A + Complex.I • B) z * h₂ z.im =
      ∫ z : ℂ, kap (A + Complex.I • B) z * IccExtend hlo ((Icc lo hi).domRestrict h₂) z.im := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z.im ∈ Icc lo hi
    · simp only [hHe _ hz]
    · simp only [kap_zero_im hA hB hf hz, zero_mul]
  have e2 : ∫ b : ℝ, IccExtend hlo ((Icc lo hi).domRestrict h₂) b * marg hA hB b =
      ∫ b in lo..hi, h₂ b * marg hA hB b := by
    rw [intervalIntegral.integral_of_le hlo, ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc lo hi)
        (fun b hb => by rw [marg_eq_zero hA hB hf hb, mul_zero])]
    exact setIntegral_congr_fun measurableSet_Icc fun b hb => by simp only [hHe b hb]
  rw [e1, integral_kap_mul hA hB hH (C := C)
    (fun b => hC _ (projIcc lo hi hlo b).2), e2]
  obtain ⟨j1, k1⟩ := vert_integral_abs_sum hlo hd hd₁ hc (Finset.univ.val.map hB.eigenvalues)
    (fun β hβ => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hβ
      exact hf.eigenvalues_mem hB i)
  obtain ⟨c, -, hcA⟩ := exists_formIn A
  obtain ⟨j2, k2⟩ := vert_integral_abs_sum hlo hd hd₁ hc
    ((A + Complex.I • B).charpoly.roots.map Complex.im)
    (fun β hβ => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hβ
      exact (roots_box hA hB hcA hf hz).2)
  obtain ⟨hcard, hsum⟩ := vert_roots_card_sum hA hB
  have hcard' : (Finset.univ.val.map hB.eigenvalues).card = d := by simp
  have hsum' : (Finset.univ.val.map hB.eigenvalues).sum = ∑ i, hB.eigenvalues i := rfl
  rw [hcard, hsum] at k2
  rw [hcard', hsum'] at k1
  have e3 : ∀ b, h₂ b * marg hA hB b = Real.pi *
      (h₂ b * ((Finset.univ.val.map hB.eigenvalues).map fun β => |β - b|).sum -
        h₂ b * (((A + Complex.I • B).charpoly.roots.map Complex.im).map fun β => |β - b|).sum) := by
    intro b
    rw [Multiset.map_map, Multiset.map_map]
    simp only [marg, Function.comp_def, Finset.sum]
    ring
  simp only [e3]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub j1 j2, k1, k2,
    Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, Finset.sum]
  ring

end M14
