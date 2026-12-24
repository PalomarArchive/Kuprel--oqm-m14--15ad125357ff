module

public import M14.KapCau
public import M14.MarginalA

/-! # The marginal of the Jensen defect on a horizontal line -/

open Matrix MeasureTheory Set Filter Topology
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The defect vanishes when the real part is outside the range of the form of `A`. -/
theorem mg_kap_zero {A B : Mat (Fin d)} (hB : B.IsHermitian) (b : ℝ) {c a : ℝ}
    (h1 : FormIn A (-c) c) (ha : c < |a|) :
    kap (A + Complex.I • B) (a + b * Complex.I) = 0 := by
  refine kap_eq_zero _ fun x hx h0 => ?_
  have hn : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have hBi : (star x ⬝ᵥ B *ᵥ x).im = 0 := hB.im_star_dotProduct_mulVec_self x
  have h2 := h1 x
  rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, dotProduct_smul] at h0
  generalize star x ⬝ᵥ A *ᵥ x = p at *
  generalize star x ⬝ᵥ B *ᵥ x = q at *
  generalize star x ⬝ᵥ x = n at *
  obtain ⟨hn1, hn2⟩ := Complex.lt_def.1 hn
  have h3 := congrArg Complex.re h0
  simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, hBi] at h3 hn1 hn2
  rw [← hn2] at h3
  have h4 : p.re = a * n.re := by linarith
  rcases lt_abs.1 ha with h | h
  · nlinarith [h2.1, h2.2, mul_pos (sub_pos.2 h) hn1]
  · nlinarith [h2.1, h2.2, mul_pos (sub_pos.2 h) hn1]

theorem integrable_marginal {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) :
    Integrable fun a : ℝ => kap (A + Complex.I • B) (a + b * Complex.I) := by
  obtain ⟨c, hc, h1⟩ := exists_formIn A
  have h2 := ((integrable_kap_cau hA hB b one_pos).norm).const_mul (Real.pi * (c ^ 2 + 1))
  refine h2.mono' ?_ (Eventually.of_forall fun a => ?_)
  · exact ((measurable_kap _).comp (by fun_prop)).aestronglyMeasurable
  · rcases lt_or_ge c |a| with h | h
    · rw [mg_kap_zero hB b h1 h]
      simp
    · have h3 : a ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs a]
        exact pow_le_pow_left₀ (abs_nonneg a) h 2
      have hpi := Real.pi_pos
      have h4 : 1 ≤ Real.pi * (c ^ 2 + 1) * cau 1 a := by
        unfold cau
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
      have h5 : 0 ≤ cau 1 a := by
        unfold cau
        positivity
      rw [norm_mul, Real.norm_of_nonneg h5]
      nlinarith [norm_nonneg (kap (A + Complex.I • B) (a + b * Complex.I))]

/-- The kernel of width `η`, rescaled to height one, tends to one. -/
theorem mg_phi_tendsto {k : ℝ → ℝ} (hk : Integrable k) :
    Tendsto (fun η : ℝ => Real.pi * η * ∫ a, k a * cau η a) atTop (𝓝 (∫ a, k a)) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun η : ℝ => ∫ a, k a * (η ^ 2 / (a ^ 2 + η ^ 2))) atTop (𝓝 (∫ a, k a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖k a‖) ?_ ?_ hk.norm ?_
    · refine Eventually.of_forall fun η => hk.aestronglyMeasurable.mul ?_
      exact (by fun_prop : Measurable fun a : ℝ => η ^ 2 / (a ^ 2 + η ^ 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun η => Eventually.of_forall fun a => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg a]) (by positivity)
    · refine Eventually.of_forall fun a => ?_
      have hinv : Tendsto (fun η : ℝ => η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h2 : Tendsto (fun η : ℝ => k a * (1 / (1 + (a * η⁻¹) ^ 2))) atTop (𝓝 (k a)) := by
        have h3 : Tendsto (fun η : ℝ => 1 + (a * η⁻¹) ^ 2) atTop (𝓝 1) := by
          simpa using ((hinv.const_mul a).pow 2).const_add 1
        simpa using (h3.inv₀ one_ne_zero).const_mul (k a)
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with η hη
      congr 1
      field_simp
      ring
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [cau]
  field_simp

/-- The limit of one root term. -/
theorem mg_root_tendsto (x q : ℝ) :
    Tendsto (fun η : ℝ => η * (Real.log ((x / η) ^ 2 + (q / η + 1) ^ 2) / 2)) atTop (𝓝 q) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log ((x * t) ^ 2 + (q * t + 1) ^ 2) / 2) q 0 := by
    have h2 : HasDerivAt (fun t : ℝ => x * t) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul x
    have h3 : HasDerivAt (fun t : ℝ => q * t + 1) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul q).add_const 1
    have h4 := (((h2.fun_pow 2).fun_add (h3.fun_pow 2)).log (by norm_num)).div_const 2
    refine h4.congr_deriv ?_
    norm_num
  have h5 := h1.tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  refine h5.congr fun η => ?_
  simp [div_eq_mul_inv]

theorem mg_root_log (x : ℝ) {q η : ℝ} (hq : 0 ≤ q) (hη : 0 < η) :
    Real.log (x ^ 2 + (q + η) ^ 2) / 2 =
      Real.log ((x / η) ^ 2 + (q / η + 1) ^ 2) / 2 + Real.log η := by
  have h1 : x ^ 2 + (q + η) ^ 2 = ((x / η) ^ 2 + (q / η + 1) ^ 2) * η ^ 2 := by
    field_simp
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

theorem mg_eig_log (x : ℝ) {η : ℝ} (hη : 0 < η) :
    Real.log (x ^ 2 + η ^ 2) / 2 = mgG (x / η) + Real.log η := by
  have h1 : x ^ 2 + η ^ 2 = (1 + (x / η) ^ 2) * η ^ 2 := by
    field_simp
    ring
  unfold mgG
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

theorem mg_cau_eq (y : ℝ) : cau 1 y = Real.pi⁻¹ * (1 + y ^ 2)⁻¹ := by
  have hpi := Real.pi_pos
  unfold cau
  field_simp
  ring

theorem mg_cau_integrable : Integrable (cau 1) := by
  rw [funext mg_cau_eq]
  exact integrable_inv_one_add_sq.const_mul _

theorem mg_cau_integral : ∫ y, cau 1 y = 1 := by
  rw [funext mg_cau_eq, integral_const_mul, integral_univ_inv_one_add_sq]
  exact inv_mul_cancel₀ Real.pi_ne_zero

/-- The eigenvalue term, rescaled. -/
theorem mg_eig_term {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {η : ℝ}
    (hη : 1 ≤ η) :
    Real.pi * η * (∫ y : ℝ, (∑ i, Real.log ((pencil_herm hA hS 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
      * cau 1 y) = (∫ v, mgF hA hS η v) + Real.pi * η * (d * Real.log η) := by
  have h0 : 0 < η := by linarith
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun y =>
    (∑ i, mgG ((pencil_herm hA hS 1 y).eigenvalues i / η)) * cau 1 y with hg
  have h1 : mgF hA hS η = fun v => Real.pi * η ^ 2 * g (η * v) := by
    funext v
    simp only [mgF, hg, cau]
    field_simp
  have h2 : Integrable g := by
    have h3 := mgF_integrable hA hS hη
    rw [h1] at h3
    have h4 := h3.const_mul (Real.pi * η ^ 2)⁻¹
    rw [← integrable_comp_mul_left_iff g h0.ne']
    refine h4.congr (Eventually.of_forall fun v => ?_)
    simp only
    field_simp
  have h3 : (∫ y : ℝ, (∑ i, Real.log ((pencil_herm hA hS 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
      * cau 1 y) = (∫ y, g y) + d * Real.log η := by
    have h4 : ∀ y : ℝ, (∑ i, Real.log ((pencil_herm hA hS 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
        * cau 1 y = g y + d * Real.log η * cau 1 y := by
      intro y
      simp only [hg]
      rw [← add_mul, Finset.sum_congr rfl fun i _ => mg_eig_log _ h0, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [funext h4, integral_add h2 (mg_cau_integrable.const_mul _), integral_const_mul,
      mg_cau_integral, mul_one]
  rw [h3, h1, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 h0),
    smul_eq_mul]
  field_simp

/-- The root term, rescaled. -/
theorem mg_root_term (Z : Mat (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    (Z.charpoly.roots.map fun z => Real.log (z.re ^ 2 + (|z.im - b| + η) ^ 2) / 2).sum =
      (Z.charpoly.roots.map fun z =>
        Real.log ((z.re / η) ^ 2 + (|z.im - b| / η + 1) ^ 2) / 2).sum + d * Real.log η := by
  have hcard : Z.charpoly.roots.card = d := by
    rw [← (IsAlgClosed.splits Z.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  rw [Multiset.map_congr rfl fun z _ => mg_root_log z.re (abs_nonneg (z.im - b)) hη,
    Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul]

theorem integral_marginal {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) :
    ∫ a : ℝ, kap (A + Complex.I • B) (a + b * Complex.I) =
      Real.pi * (∑ i, |hB.eigenvalues i - b| -
        ((A + Complex.I • B).charpoly.roots.map fun z => |z.im - b|).sum) := by
  have h1 := mg_phi_tendsto (integrable_marginal hA hB b)
  have h2 := mgF_integral_tendsto hA (sub_herm hB b)
  rw [sum_eigenvalues_sub hB b (sub_herm hB b) fun x => |x|] at h2
  have h3 := tendsto_multiset_sum (A + Complex.I • B).charpoly.roots
    fun z _ => mg_root_tendsto z.re |z.im - b|
  have h4 := h2.sub (h3.const_mul Real.pi)
  rw [← mul_sub] at h4
  refine tendsto_nhds_unique h1 (h4.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with η hη
  have h0 : 0 < η := by linarith
  rw [integral_kap_cau hA hB b h0, mul_sub, mg_eig_term hA (sub_herm hB b) hη,
    mg_root_term _ b h0, Multiset.sum_map_mul_left]
  ring

end M14
