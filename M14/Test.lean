module

public import M14.Struct

/-!
# The test functions

`psi x = x - 1 - log x`, evaluated at `a ^ p * b / r`, its Laplacian `lap p r`, and the two
pieces of both, cut at `a ^ p * b = r`.
-/

@[expose] public noncomputable section
namespace M14

/-- `x - 1 - log x`. -/
def psi (x : ℝ) : ℝ := x - 1 - Real.log x

/-- The Laplacian of `psi (a ^ p * b / r)`. -/
def lap (p r : ℝ) (x : ℝ × ℝ) : ℝ :=
  p * (p - 1) * x.1 ^ (p - 2) * x.2 / r + p / x.1 ^ 2 + 1 / x.2 ^ 2

/-- The piece below the cut. -/
def gLow (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then psi (x.1 ^ p * x.2 / r) else 0

/-- Its Laplacian. -/
def lLow (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then lap p r x else 0

/-- The piece above the cut. -/
def gUp (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then 0 else psi (x.1 ^ p * x.2 / r)

/-- Its Laplacian. -/
def lUp (p r : ℝ) (x : ℝ × ℝ) : ℝ := if x.1 ^ p * x.2 < r then 0 else lap p r x

theorem psi_one : psi 1 = 0 := by simp [psi]

theorem psi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ psi x := by
  have := Real.log_le_sub_one_of_pos hx
  unfold psi
  linarith

theorem lap_nonneg {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    0 ≤ lap p r x := by
  unfold lap
  have h3 : 0 < x.1 ^ (p - 2) := Real.rpow_pos_of_pos h1 _
  have h4 : 0 ≤ p - 1 := by linarith
  positivity

theorem low_add_up (p r : ℝ) (x : ℝ × ℝ) : gLow p r x + gUp p r x = psi (x.1 ^ p * x.2 / r) := by
  unfold gLow gUp
  split_ifs <;> simp

theorem lLow_add_lUp (p r : ℝ) (x : ℝ × ℝ) : lLow p r x + lUp p r x = lap p r x := by
  unfold lLow lUp
  split_ifs <;> simp

end M14
