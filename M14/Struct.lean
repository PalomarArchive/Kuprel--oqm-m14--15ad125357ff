module

public import M14.Defs

/-!
# The planar functional

`Planar A B` records what the later files use of the planar measure of a pair `A, B`: finitely many
points and a finite measure, both inside a box in the open quadrant, such that every wave
`h (s a + t b)` is integrated to `∑ h (eigenvalues of s A + t B)`. A function `g` is integrated by
its values at the points plus the integral of its Laplacian `l`.
-/

open Matrix MeasureTheory Set

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The quadratic form of `H` lies between `lo` and `hi`. -/
def FormIn (H : Mat (Fin d)) (lo hi : ℝ) : Prop :=
  ∀ x : Fin d → ℂ, lo * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ H *ᵥ x).re ∧
    (star x ⬝ᵥ H *ᵥ x).re ≤ hi * (star x ⬝ᵥ x).re

/-- The pencil `s A + t B`. -/
def pencil (A B : Mat (Fin d)) (s t : ℝ) : Mat (Fin d) := (s : ℂ) • A + (t : ℂ) • B

theorem pencil_herm {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (s t : ℝ) :
    (pencil A B s t).IsHermitian := by
  unfold pencil Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hA.eq, hB.eq]
  simp

/-- The planar measure of `A, B`, with the box that carries it and its wave formula. -/
structure Planar (A B : Mat (Fin d)) where
  /-- the points -/
  pt : Fin d → ℝ × ℝ
  /-- the measure -/
  mu : Measure (ℝ × ℝ)
  fin : IsFiniteMeasure mu
  /-- lower end of the box -/
  lo : ℝ
  /-- upper end of the box -/
  hi : ℝ
  lo_pos : 0 < lo
  lo_le : lo ≤ hi
  formA : FormIn A lo hi
  formB : FormIn B lo hi
  pt_mem : ∀ j, pt j ∈ Icc lo hi ×ˢ Icc lo hi
  supp : ∀ᵐ x ∂mu, x ∈ Icc lo hi ×ˢ Icc lo hi
  wave : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 0 < s + t → ∀ h h₁ h₂ : ℝ → ℝ,
    (∀ v, 0 < v → HasDerivAt h (h₁ v) v) → (∀ v, 0 < v → HasDerivAt h₁ (h₂ v) v) →
    ContinuousOn h₂ (Ioi 0) → ∀ hH : (pencil A B s t).IsHermitian,
    ∑ j, h (s * (pt j).1 + t * (pt j).2) +
      ∫ x, (s ^ 2 + t ^ 2) * h₂ (s * x.1 + t * x.2) ∂mu = ∑ i, h (hH.eigenvalues i)

/-- The functional: `g` at the points plus the integral of its Laplacian `l`. -/
def Planar.T {A B : Mat (Fin d)} (P : Planar A B) (g l : ℝ × ℝ → ℝ) : ℝ :=
  ∑ j, g (P.pt j) + ∫ x, l x ∂P.mu

end M14
