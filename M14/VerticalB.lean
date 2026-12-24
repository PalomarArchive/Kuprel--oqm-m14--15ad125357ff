module

public import M14.VerticalA

/-! # Helpers for `Vertical`: Fubini for the Jensen defect -/

open Matrix MeasureTheory Set

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The marginal of the defect at height `b`. -/
def marg {A B : Mat (Fin d)} (_hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) : ℝ :=
  Real.pi * (∑ i, |hB.eigenvalues i - b| -
    ((A + Complex.I • B).charpoly.roots.map fun z => |z.im - b|).sum)

theorem continuous_marg {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Continuous (marg hA hB) := by
  unfold marg
  refine continuous_const.mul (Continuous.sub ?_ ?_)
  · exact continuous_finsetSum _ fun i _ => by fun_prop
  · exact continuous_multiset_sum (f := fun (z : ℂ) (b : ℝ) => |z.im - b|) _
      fun i _ => by fun_prop

/-- The marginal vanishes off the box of `B`. -/
theorem marg_eq_zero {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (h : FormIn B lo hi) {b : ℝ} (hb : b ∉ Icc lo hi) : marg hA hB b = 0 := by
  have e := integral_marginal hA hB b
  have z : ∀ a : ℝ, kap (A + Complex.I • B) (a + b * Complex.I) = 0 := fun a =>
    kap_zero_im hA hB h (by simpa using hb)
  simp only [z, integral_zero] at e
  exact e.symm

theorem integrable_marg {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (marg hA hB) := by
  obtain ⟨c, -, hc⟩ := exists_formIn B
  exact (continuous_marg hA hB).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun b hb => marg_eq_zero hA hB hc hb)

/-- On a horizontal line the defect is nonnegative off finitely many points. -/
theorem kap_nonneg_ae (Z : Mat (Fin d)) (b : ℝ) :
    ∀ᵐ a : ℝ, 0 ≤ kap Z (a + b * Complex.I) := by
  have hf : ((fun a : ℝ => (a + b * Complex.I : ℂ)) ⁻¹' {z | z ∈ Z.charpoly.roots}).Finite := by
    refine Set.Finite.preimage (fun x _ y _ hxy => ?_) ?_
    · have := congrArg Complex.re hxy
      simpa using this
    · exact Z.charpoly.roots.toFinset.finite_toSet.subset fun z hz => by simpa using hz
  filter_upwards [compl_mem_ae_iff.2 (hf.measure_zero volume)] with a ha
  exact kap_nonneg Z fun h0 => ha ((vert_mem_roots_iff Z _).2 h0)

/-- The defect in real coordinates is integrable. -/
theorem integrable_kap_prod {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I))
      (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I)) :=
    (measurable_kap _).comp (by fun_prop)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun b => integrable_marginal hA hB b, ?_⟩
  refine (integrable_marg hA hB).congr (Filter.Eventually.of_forall fun b => ?_)
  refine (integral_marginal hA hB b).symm.trans (integral_congr_ae ?_)
  filter_upwards [kap_nonneg_ae (A + Complex.I • B) b] with a ha
  exact (Real.norm_of_nonneg ha).symm

theorem integrable_kap_plane {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Integrable (kap (A + Complex.I • B)) := by
  have h := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).2 (integrable_kap_prod hA hB)
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp, Complex.measurableEquivRealProd_apply, Complex.re_add_im]

/-- Fubini for a bounded continuous wave. -/
theorem integral_kap_mul {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {H : ℝ → ℝ} (hH : Continuous H) {C : ℝ} (hC : ∀ b, ‖H b‖ ≤ C) :
    ∫ z : ℂ, kap (A + Complex.I • B) z * H z.im = ∫ b : ℝ, H b * marg hA hB b := by
  have e := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I) * H p.2)
  simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im] at e
  have hi : Integrable (fun p : ℝ × ℝ => kap (A + Complex.I • B) (p.1 + p.2 * Complex.I) * H p.2)
      (volume.prod volume) :=
    (integrable_kap_prod hA hB).mul_bdd (hH.comp continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.2)
  rw [e, Measure.volume_eq_prod, integral_prod_symm _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only
  rw [integral_mul_const, integral_marginal hA hB b, mul_comm]
  rfl

/-- The roots and the eigenvalues of `B` have the same number and the same sum. -/
theorem vert_roots_card_sum {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A + Complex.I • B).charpoly.roots.map Complex.im).card = d ∧
      ((A + Complex.I • B).charpoly.roots.map Complex.im).sum = ∑ i, hB.eigenvalues i := by
  constructor
  · rw [Multiset.card_map, Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _),
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  · have h1 : ((A + Complex.I • B).charpoly.roots.map Complex.im).sum =
        ((A + Complex.I • B).charpoly.roots.sum).im :=
      (map_multiset_sum Complex.imAddGroupHom _).symm
    rw [h1, ← trace_eq_sum_roots_charpoly, trace_add, trace_smul, hA.trace_eq_sum_eigenvalues,
      hB.trace_eq_sum_eigenvalues]
    simp

end M14
