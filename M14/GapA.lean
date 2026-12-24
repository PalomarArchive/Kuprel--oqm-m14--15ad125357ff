module

public import M14.Exact
public import M14.Lower
public import M14.Exists

/-! # The evenly spread inequality at one level `r` -/

open Matrix MeasureTheory Set
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem gap_dpow_mul {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s t : ℝ) :
    dpow a s * dpow a t = dpow a (s + t) := by
  unfold dpow
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Real.rpow_add (ha i)]
  push_cast
  rfl

theorem gap_dpow_zero (a : Fin d → ℝ) : dpow a 0 = 1 := by
  unfold dpow
  simp

theorem gap_dpow_herm (a : Fin d → ℝ) (s : ℝ) : (dpow a s)ᴴ = dpow a s := by
  unfold dpow
  rw [diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem gap_dpow_posDef {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s : ℝ) : (dpow a s).PosDef := by
  unfold dpow
  refine PosDef.diagonal fun i => ?_
  exact_mod_cast Real.rpow_pos_of_pos (ha i) s

theorem gap_dpow_one_pow (a : Fin d → ℝ) (n : ℕ) : dpow a 1 ^ n = dpow a n := by
  unfold dpow
  rw [diagonal_pow]
  congr 1
  funext i
  simp

/-- The eigenvalues of `V diag(δ) V*` are the numbers `δ i`. -/
theorem gap_sum_eigenvalues_conj {K V : Mat (Fin d)} (hK : K.IsHermitian) (hV : Vᴴ * V = 1)
    (δ : Fin d → ℝ) (h : K = V * diagonal (fun i => (δ i : ℂ)) * Vᴴ) (f : ℝ → ℝ) :
    ∑ i, f (hK.eigenvalues i) = ∑ i, f (δ i) := by
  have h1 : K.charpoly = ∏ i, (Polynomial.X - Polynomial.C (δ i : ℂ)) := by
    rw [h, charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, charpoly_diagonal]
  have h2 : K.charpoly.roots = Multiset.map (fun i => (δ i : ℂ)) Finset.univ.val := by
    rw [h1, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hK.roots_charpoly_eq_eigenvalues] at h2
  have h3 := congrArg (fun s => (Multiset.map (fun z : ℂ => f z.re) s).sum) h2
  simp only [Multiset.map_map] at h3
  exact h3

section box

variable {A B : Mat (Fin d)}

/-- A function that is continuous on the box is integrable. -/
theorem Planar.gap_integrable_box (P : Planar A B) {l : ℝ × ℝ → ℝ}
    (h : ContinuousOn l (Icc P.lo P.hi ×ˢ Icc P.lo P.hi)) : Integrable l P.mu := by
  have := P.fin
  have h1 : IntegrableOn l (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) P.mu :=
    h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem P.supp] at h1

theorem Planar.gap_box_pos (P : Planar A B) {x : ℝ × ℝ}
    (hx : x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi) : 0 < x.1 ∧ 0 < x.2 :=
  ⟨P.lo_pos.trans_le hx.1.1, P.lo_pos.trans_le hx.2.1⟩

theorem Planar.gap_integrable_lap (P : Planar A B) (p r : ℝ) : Integrable (lap p r) P.mu := by
  refine P.gap_integrable_box ?_
  have h1 : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, x.1 ≠ 0 := fun x hx => (P.gap_box_pos hx).1.ne'
  have h2 : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, x.2 ≠ 0 := fun x hx => (P.gap_box_pos hx).2.ne'
  have h3 : ContinuousOn (fun x : ℝ × ℝ => x.1 ^ (p - 2)) (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) :=
    continuousOn_fst.rpow_const fun x hx => Or.inl (h1 x hx)
  have h4 : ContinuousOn (fun x : ℝ × ℝ => p / x.1 ^ 2) (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) :=
    continuousOn_const.div (continuousOn_fst.pow 2) fun x hx => pow_ne_zero 2 (h1 x hx)
  have h5 : ContinuousOn (fun x : ℝ × ℝ => 1 / x.2 ^ 2) (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) :=
    continuousOn_const.div (continuousOn_snd.pow 2) fun x hx => pow_ne_zero 2 (h2 x hx)
  exact ((((continuousOn_const.mul h3).mul continuousOn_snd).div_const r).add h4).add h5

theorem gap_measurableSet_cut (p r : ℝ) : MeasurableSet {x : ℝ × ℝ | x.1 ^ p * x.2 < r} :=
  measurableSet_lt (by fun_prop) measurable_const

theorem Planar.gap_integrable_lLow (P : Planar A B) (p r : ℝ) : Integrable (lLow p r) P.mu := by
  have h : lLow p r = {x : ℝ × ℝ | x.1 ^ p * x.2 < r}.indicator (lap p r) := by
    funext x
    simp [lLow, indicator_apply]
  rw [h]
  exact (P.gap_integrable_lap p r).indicator (gap_measurableSet_cut p r)

theorem Planar.gap_integrable_lUp (P : Planar A B) (p r : ℝ) : Integrable (lUp p r) P.mu := by
  have h : lUp p r = fun x => lap p r x - lLow p r x := by
    funext x
    rw [← lLow_add_lUp]
    ring
  rw [h]
  exact (P.gap_integrable_lap p r).sub (P.gap_integrable_lLow p r)

/-- The functional splits at the cut. -/
theorem Planar.gap_T_split (P : Planar A B) (p r : ℝ) :
    P.T (gLow p r) (lLow p r) + P.T (gUp p r) (lUp p r) =
      P.T (fun x => psi (x.1 ^ p * x.2 / r)) (lap p r) := by
  unfold Planar.T
  simp_rw [← low_add_up, ← lLow_add_lUp]
  rw [integral_add (P.gap_integrable_lLow p r) (P.gap_integrable_lUp p r), Finset.sum_add_distrib]
  ring

theorem gap_gUp_nonneg (p : ℝ) {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    0 ≤ gUp p r x := by
  unfold gUp
  split_ifs
  · exact le_rfl
  · have := Real.rpow_pos_of_pos h1 p
    exact psi_nonneg (by positivity)

theorem gap_lUp_nonneg {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {x : ℝ × ℝ} (h1 : 0 < x.1)
    (h2 : 0 < x.2) : 0 ≤ lUp p r x := by
  unfold lUp
  split_ifs
  · exact le_rfl
  · exact lap_nonneg hp hr h1 h2

theorem Planar.gap_T_up_nonneg (P : Planar A B) {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) :
    0 ≤ P.T (gUp p r) (lUp p r) := by
  unfold Planar.T
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (integral_nonneg_of_ae ?_)
  · have h := P.gap_box_pos (P.pt_mem j)
    exact gap_gUp_nonneg p hr h.1 h.2
  · filter_upwards [P.supp] with x hx
    have h := P.gap_box_pos hx
    exact gap_lUp_nonneg hp hr h.1 h.2

end box

theorem gap_psi_sub_min (p : ℝ) {c r : ℝ} (hr : 0 < r) :
    psi (c / r) - psi (min c r / r) = gUp p r (1, c) := by
  unfold gUp
  simp only [Real.one_rpow, one_mul]
  split_ifs with h
  · rw [min_eq_left h.le, sub_self]
  · rw [min_eq_right (not_lt.1 h), div_self hr.ne', psi_one, sub_zero]

/-- Cutting the eigenvalues of `sand a p B` at `r` gives a smaller matrix `B'`. -/
theorem gap_exists_cut {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    (p : ℝ) {r : ℝ} (hr : 0 < r) : ∃ B' : Mat (Fin d), ∃ hB' : B'.PosDef,
      (B - B').PosSemidef ∧ ∀ f : ℝ → ℝ,
        ∑ i, f ((sand_herm a p hB'.isHermitian).eigenvalues i) =
          ∑ i, f (min ((sand_herm a p hB.isHermitian).eigenvalues i) r) := by
  have hc : ∀ i, 0 < (sand_herm a p hB.isHermitian).eigenvalues i :=
    (sand_posDef ha p hB).eigenvalues_pos
  have hspec := (sand_herm a p hB.isHermitian).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hV1 := Unitary.coe_star_mul_self (sand_herm a p hB.isHermitian).eigenvectorUnitary
  set c := (sand_herm a p hB.isHermitian).eigenvalues with hcdef
  set V : Mat (Fin d) := ((sand_herm a p hB.isHermitian).eigenvectorUnitary : Mat (Fin d))
  have hV : Vᴴ * V = 1 := hV1
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hC : sand a p B = V * diagonal (fun i => (c i : ℂ)) * Vᴴ := hspec
  have hE1 : dpow a (p / 2) * dpow a (-(p / 2)) = 1 := by
    rw [gap_dpow_mul ha, add_neg_cancel, gap_dpow_zero]
  have hE2 : dpow a (-(p / 2)) * dpow a (p / 2) = 1 := by
    rw [gap_dpow_mul ha, neg_add_cancel, gap_dpow_zero]
  have hEh := gap_dpow_herm a (-(p / 2))
  set E := dpow a (p / 2) with hE
  set E' := dpow a (-(p / 2)) with hE'
  set K : Mat (Fin d) := V * diagonal (fun i => ((min (c i) r : ℝ) : ℂ)) * Vᴴ with hK
  have hKpos : K.PosDef := by
    refine PosDef.mul_mul_conjTranspose_same (PosDef.diagonal fun i => ?_) ?_
    · exact_mod_cast lt_min (hc i) hr
    · intro x y hxy
      have h := congrArg (fun z => z ᵥ* Vᴴ) hxy
      simpa [vecMul_vecMul, hV'] using h
  have hpos : (E' * K * E').PosDef := by
    have h := hKpos.mul_mul_conjTranspose_same (B := E') (by
      intro x y hxy
      have h := congrArg (fun z => z ᵥ* E) hxy
      simpa [vecMul_vecMul, hE2] using h)
    rwa [hEh] at h
  have hB2 : B = E' * sand a p B * E' := by
    have h : E' * (E * B * E) * E' = (E' * E) * B * (E * E') := by
      simp only [Matrix.mul_assoc]
    unfold sand
    rw [← hE, h, hE1, hE2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨E' * K * E', hpos, ?_, fun f => ?_⟩
  · have h1 : B - E' * K * E' =
        E' * (V * diagonal (fun i => ((c i - min (c i) r : ℝ) : ℂ)) * Vᴴ) * E'ᴴ := by
      have h2 : diagonal (fun i => ((c i - min (c i) r : ℝ) : ℂ)) =
          diagonal (fun i => (c i : ℂ)) - diagonal (fun i => ((min (c i) r : ℝ) : ℂ)) := by
        rw [diagonal_sub]
        congr 1
        funext i
        push_cast
        rfl
      rw [hEh, h2, Matrix.mul_sub, Matrix.sub_mul, ← hC, ← hK, Matrix.mul_sub, Matrix.sub_mul,
        ← hB2]
    rw [h1]
    refine PosSemidef.mul_mul_conjTranspose_same
      (PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun i => ?_) V) E'
    have h3 : 0 ≤ c i - min (c i) r := sub_nonneg.2 (min_le_left _ _)
    exact Complex.zero_le_real.2 h3
  · refine gap_sum_eigenvalues_conj _ hV (fun i => min (c i) r) ?_ f
    have h : E * (E' * K * E') * E = (E * E') * K * (E' * E) := by
      simp only [Matrix.mul_assoc]
    unfold sand
    rw [← hE, h, hE1, hE2, Matrix.one_mul, Matrix.mul_one]

/-- The inequality at one level. -/
theorem gap_level {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {B : Mat (Fin d)} (hB : B.PosDef)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (P : Planar (dpow a 1) B) {r : ℝ} (hr : 0 < r) :
    ∑ i, gUp (n / m) r (1, (sand_herm a (n / m) hB.isHermitian).eigenvalues i) ≤
      P.T (gUp (n / m) r) (lUp (n / m) r) := by
  have hp : (1 : ℝ) ≤ (n : ℝ) / m := by
    rw [one_le_div (by exact_mod_cast hm)]
    exact_mod_cast hmn
  obtain ⟨B', hB', hle, hf⟩ := gap_exists_cut ha hB (n / m) hr
  obtain ⟨P'⟩ := exists_planar (gap_dpow_posDef ha 1) hB'
  have h1 := lower_mono (gap_dpow_posDef ha 1).isHermitian hB'.isHermitian hB.isHermitian P' P hle
    (hm.trans hmn) hm hr
  have h2 := P'.gap_T_up_nonneg hp hr
  have h3 := P'.gap_T_split (n / m) r
  have h4 := P.gap_T_split (n / m) r
  rw [P'.T_psi ha hB' _ hr, hf fun x => psi (x / r)] at h3
  rw [P.T_psi ha hB _ hr] at h4
  simp_rw [← gap_psi_sub_min _ hr]
  rw [Finset.sum_sub_distrib]
  linarith

end M14
