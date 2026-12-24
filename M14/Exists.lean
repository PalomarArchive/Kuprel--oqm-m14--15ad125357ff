module

public import M14.Vertical

/-! # Every pair of positive definite matrices has a planar measure -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem exi_dot_nonneg (x : Fin d → ℂ) : 0 ≤ (star x ⬝ᵥ x).re :=
  (Complex.le_def.1 (dotProduct_star_self_nonneg x)).1

theorem exi_form_mono {H : Mat (Fin d)} {lo hi lo' hi' : ℝ} (h : FormIn H lo hi) (h₁ : lo' ≤ lo)
    (h₂ : hi ≤ hi') : FormIn H lo' hi' := fun x =>
  ⟨(mul_le_mul_of_nonneg_right h₁ (exi_dot_nonneg x)).trans (h x).1,
    (h x).2.trans (mul_le_mul_of_nonneg_right h₂ (exi_dot_nonneg x))⟩

theorem exi_form_pencil {A B : Mat (Fin d)} {lo hi : ℝ} (hA : FormIn A lo hi) (hB : FormIn B lo hi)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    FormIn (pencil A B s t) ((s + t) * lo) ((s + t) * hi) := by
  intro x
  have e : (star x ⬝ᵥ (pencil A B s t) *ᵥ x).re =
      s * (star x ⬝ᵥ A *ᵥ x).re + t * (star x ⬝ᵥ B *ᵥ x).re := by
    unfold pencil
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp
  have a1 := mul_le_mul_of_nonneg_left (hA x).1 hs
  have a2 := mul_le_mul_of_nonneg_left (hA x).2 hs
  have b1 := mul_le_mul_of_nonneg_left (hB x).1 ht
  have b2 := mul_le_mul_of_nonneg_left (hB x).2 ht
  rw [e]
  constructor <;> nlinarith

/-- The eigenvalues of `w • Z` are `w` times those of `Z`. -/
theorem exi_roots_smul (Z : Mat (Fin d)) {w : ℂ} (hw : w ≠ 0) :
    (w • Z).charpoly.roots = Z.charpoly.roots.map (w * ·) := by
  have e : (w • Z).charpoly = Z.charpoly.scaleRoots w := by
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, x = w * y := ⟨w⁻¹ * x, by field_simp⟩
    rw [Polynomial.scaleRoots_eval_mul, Matrix.eval_charpoly, Matrix.eval_charpoly,
      charpoly_natDegree_eq_dim, ← det_smul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_sub]
  rw [e, Polynomial.roots_scaleRoots _ hw.isUnit]

/-- The eigenvalues as a finite family. -/
theorem exi_exists_roots (Z : Mat (Fin d)) :
    ∃ f : Fin d → ℂ, (Finset.univ : Finset (Fin d)).val.map f = Z.charpoly.roots := by
  have hc : Z.charpoly.roots.toList.length = d := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  refine ⟨fun i => Z.charpoly.roots.toList.get (Fin.cast hc.symm i), ?_⟩
  rw [Fin.univ_val_map, ← List.ofFn_congr hc, List.ofFn_get, Multiset.coe_toList]

theorem exi_ae_det_ne (Z : Mat (Fin d)) :
    ∀ᵐ z : ℂ, (Z - z • (1 : Mat (Fin d))).det ≠ 0 := by
  have hf : (Z.charpoly.roots.toFinset : Set ℂ).Countable := (Finset.finite_toSet _).countable
  filter_upwards [hf.ae_notMem volume] with z hz h0
  have h := norm_det_eq_roots Z z
  rw [h0, norm_zero] at h
  obtain ⟨r, hr, hzr⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h.symm)
  have : z = r := sub_eq_zero.1 (norm_eq_zero.1 hzr)
  exact hz (by simpa [this] using hr)

/-- Rotation and scaling of the plane. -/
theorem exi_integral_mul_left {w : ℂ} (hw : w ≠ 0) (F : ℂ → ℝ) :
    ∫ z, F z = Complex.normSq w * ∫ z, F (w * z) := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ w) = Complex.normSq w := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := LinearMap.mulLeft ℝ w) (by rw [hdet]; exact hn.ne')
  have he : MeasurableEmbedding (LinearMap.mulLeft ℝ w) :=
    (Homeomorph.mulLeft₀ w hw).measurableEmbedding
  have hi := he.integral_map (μ := volume) F
  rw [hm, integral_smul_measure, hdet, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.2 hn), smul_eq_mul] at hi
  have hi' : (Complex.normSq w)⁻¹ * ∫ z, F z = ∫ z, F (w * z) := hi
  rw [← hi']
  field_simp

/-- The planar density. -/
def exiDens (Z : Mat (Fin d)) : Measure (ℝ × ℝ) :=
  (volume.withDensity fun z => ENNReal.ofReal (kap Z z / (2 * Real.pi))).map
    Complex.measurableEquivRealProd

theorem exi_measurable_dens (Z : Mat (Fin d)) :
    Measurable fun z => ENNReal.ofReal (kap Z z / (2 * Real.pi)) :=
  ((measurable_kap Z).div_const _).ennreal_ofReal

theorem exi_integral_dens (Z : Mat (Fin d)) (l : ℝ × ℝ → ℝ) :
    ∫ x, l x ∂(exiDens Z) = (2 * Real.pi)⁻¹ * ∫ z : ℂ, kap Z z * l (z.re, z.im) := by
  unfold exiDens
  rw [integral_map_equiv, integral_withDensity_eq_integral_toReal_smul₀
    (exi_measurable_dens Z).aemeasurable (by simp), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [exi_ae_det_ne Z] with z hz
  have h0 : 0 ≤ kap Z z / (2 * Real.pi) := div_nonneg (kap_nonneg Z hz) (by positivity)
  simp only [ENNReal.toReal_ofReal h0, smul_eq_mul, Complex.measurableEquivRealProd_apply]
  ring

/-- The wave formula, first as an integral over the complex plane. -/
theorem exi_wave {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi) (fA : FormIn A lo hi) (fB : FormIn B lo hi)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) {h h₁ h₂ : ℝ → ℝ}
    (hd : ∀ v, 0 < v → HasDerivAt h (h₁ v) v) (hd₁ : ∀ v, 0 < v → HasDerivAt h₁ (h₂ v) v)
    (hc : ContinuousOn h₂ (Ioi 0)) (hH : (pencil A B s t).IsHermitian) :
    (s ^ 2 + t ^ 2) * ∫ z : ℂ, kap (A + Complex.I • B) z * h₂ (s * z.re + t * z.im) =
      2 * Real.pi * (∑ i, h (hH.eigenvalues i) -
        ((A + Complex.I • B).charpoly.roots.map fun z => h (s * z.re + t * z.im)).sum) := by
  set Z := A + Complex.I • B with hZ
  set w : ℂ := ⟨t, s⟩ with hwdef
  have hw : w ≠ 0 := by
    intro h0
    have h1 : t = 0 := congrArg Complex.re h0
    have h2 : s = 0 := congrArg Complex.im h0
    linarith
  have hwe : w = (t : ℂ) + (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hwdef]
  have him : ∀ z : ℂ, (w * z).im = s * z.re + t * z.im := by
    intro z
    simp only [Complex.mul_im, hwdef]
    ring
  have hn : Complex.normSq w = s ^ 2 + t ^ 2 := by
    simp only [Complex.normSq_apply, hwdef]
    ring
  have hwZ : pencil A B t (-s) + Complex.I • pencil A B s t = w • Z := by
    ext i j
    simp only [pencil, hZ, hwe, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (-(s : ℂ) * B i j) * Complex.I_sq
  have hpos : ∀ v ∈ Icc ((s + t) * lo) ((s + t) * hi), 0 < v := fun v hv =>
    (mul_pos hst hlo).trans_le hv.1
  have key := integral_vertical (pencil_herm hA hB t (-s)) hH
    (mul_le_mul_of_nonneg_left hle hst.le) (exi_form_pencil fA fB hs ht)
    (fun v hv => hd v (hpos v hv)) (fun v hv => hd₁ v (hpos v hv)) (hc.mono hpos)
  rw [hwZ, exi_roots_smul Z hw, Multiset.map_map, exi_integral_mul_left hw, hn] at key
  simp only [Function.comp_def, him] at key
  rw [← key]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [exi_ae_det_ne Z] with z hz
  rw [kap_smul Z hw hz]

theorem exists_planar {A B : Mat (Fin d)} (hA : A.PosDef) (hB : B.PosDef) :
    Nonempty (Planar A B) := by
  obtain ⟨a, a', ha, haa, fA⟩ := PosDef.exists_formIn hA
  obtain ⟨b, b', hb, hbb, fB⟩ := PosDef.exists_formIn hB
  have fA' := exi_form_mono fA (min_le_left a b) (le_max_left a' b')
  have fB' := exi_form_mono fB (min_le_right a b) (le_max_right a' b')
  have hlo : 0 < min a b := lt_min ha hb
  have hle : min a b ≤ max a' b' := (min_le_left _ _).trans (haa.trans (le_max_left _ _))
  have hA' := hA.isHermitian
  have hB' := hB.isHermitian
  obtain ⟨f, hf⟩ := exi_exists_roots (A + Complex.I • B)
  have hfin : IsFiniteMeasure (exiDens (A + Complex.I • B)) := by
    have := isFiniteMeasure_withDensity_ofReal
      ((integrable_kap hA' hB').div_const (2 * Real.pi)).hasFiniteIntegral
    unfold exiDens
    infer_instance
  refine ⟨{
    pt := fun j => ((f j).re, (f j).im)
    mu := exiDens (A + Complex.I • B)
    fin := hfin
    lo := min a b
    hi := max a' b'
    lo_pos := hlo
    lo_le := hle
    formA := fA'
    formB := fB'
    pt_mem := fun j => ?_
    supp := ?_
    wave := ?_ }⟩
  · have hj : f j ∈ (A + Complex.I • B).charpoly.roots := by
      rw [← hf]
      exact Multiset.mem_map_of_mem f (Finset.mem_univ j)
    exact roots_mem hA' hB' fA' fB' hj
  · unfold exiDens
    rw [Complex.measurableEquivRealProd.measurableEmbedding.ae_map_iff,
      ae_withDensity_iff (exi_measurable_dens _)]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have hk : kap (A + Complex.I • B) z ≠ 0 := fun h0 => hz (by simp [h0])
    exact ⟨by_contra fun h => hk (kap_eq_zero_of_re hA' hB' fA' h),
      by_contra fun h => hk (kap_eq_zero_of_im hA' hB' fB' h)⟩
  · intro s t hs ht hst h h₁ h₂ hd hd₁ hc hH
    have key := exi_wave hA' hB' hlo hle fA' fB' hs ht hst hd hd₁ hc hH
    have hsum : ((A + Complex.I • B).charpoly.roots.map fun z => h (s * z.re + t * z.im)).sum =
        ∑ j, h (s * (f j).re + t * (f j).im) := by
      rw [← hf, Multiset.map_map]
      rfl
    rw [hsum] at key
    rw [integral_const_mul, exi_integral_dens]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have e : ∀ J : ℝ, (s ^ 2 + t ^ 2) * ((2 * Real.pi)⁻¹ * J) =
        (2 * Real.pi)⁻¹ * ((s ^ 2 + t ^ 2) * J) := fun J => by ring
    rw [e, key, inv_mul_cancel_left₀ hpi]
    ring

end M14
