import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Regular polygons

This file develops the elementary geometry of regular polygons inscribed in a
circle, as a complement to `Mathlib/Geometry/Euclidean`. A regular `n`-gon is
presented via its vertices on a circle of radius `R`, obtained by repeatedly
rotating an initial vertex by the central angle `2π/n`.

The headline application is the regular pentagon, whose diagonal-to-side ratio
is the golden ratio `φ` (defined in `Mathlib/NumberTheory/Real/GoldenRatio`),
linking number theory and plane geometry.

Author: Warren Wong
-/

open Real

namespace EuclideanGeometry

noncomputable section

/-- The `k`-th vertex of a regular `n`-gon inscribed in the circle of radius `R`
    centred at the origin, with first vertex `R` (on the positive real axis). -/
def regularPolygonVertex (n : ℕ) (R : ℝ) (k : ℕ) : ℂ :=
  R * Complex.exp (Complex.I * ((2 * Real.pi / n) * k))

/-- The side length of a regular `n`-gon of circumradius `R`. -/
def regularPolygonSide (n : ℕ) (R : ℝ) : ℝ :=
  2 * R * Real.sin (↑(Real.pi / n))

/-- The side length is `2R·sin(π/n)`. -/
theorem regularPolygon_side_eq (n : ℕ) (R : ℝ) (hn : 0 < n) (hR : 0 ≤ R) :
    ‖regularPolygonVertex n R 1 - regularPolygonVertex n R 0‖ = regularPolygonSide n R := by
  unfold regularPolygonVertex regularPolygonSide
  simp only [Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one]
  norm_cast
  rw [← mul_one (↑R : ℂ)]
  nth_rw 2 [← mul_one (↑R * 1 : ℂ)]
  rw [← mul_sub]
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul]
  have : 0 ≤ Real.sin (Real.pi / n) := by
    apply Real.sin_nonneg_of_mem_Icc
    constructor
    · exact le_of_lt (div_pos Real.pi_pos (Nat.cast_pos.mpr hn))
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
        (calc (π : ℝ) = π * 1 := by rw [mul_one]
          _ ≤ π * ↑n :=
            mul_le_mul_of_nonneg_left
              (Nat.one_le_cast.mpr (Nat.succ_le_iff.mp hn)) (LT.lt.le Real.pi_pos))
  rw [norm_mul]
  field_simp
  rw [norm_of_nonneg this, Complex.norm_real, norm_of_nonneg hR]
  rw [norm_one (α := ℂ), norm_ofNat]
  ring

/-- For a regular pentagon, the ratio of a diagonal to a side is the golden
    ratio `φ`. -/
theorem regularPentagon_diagonal_over_side (R : ℝ) (hR : 0 < R) :
    ‖regularPolygonVertex 5 R 2 - regularPolygonVertex 5 R 0‖
      / ‖regularPolygonVertex 5 R 1 - regularPolygonVertex 5 R 0‖ = Real.goldenRatio := by
  unfold regularPolygonVertex
  simp only [Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one]
  norm_cast
  rw [← mul_one (↑R : ℂ)]
  nth_rw 2 [← mul_one (↑R * 1 : ℂ)]
  nth_rw 4 [← mul_one (↑R * 1 : ℂ)]
  rw [← mul_sub, ← mul_sub]
  simp only [norm_mul]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [norm_mul]
  -- sin(2π/5) and sin(π/5) are positive
  have h1 : 0 < Real.sin (Real.pi / 5) := by
    apply Real.sin_pos_of_mem_Ioo
    constructor
    · exact div_pos Real.pi_pos (by norm_num)
    · exact (div_lt_iff₀ (by norm_num : 0 < (5 : ℝ))).mpr
        (calc (π : ℝ) = π * 1 := by rw [mul_one]
          _ < π * 5 := mul_lt_mul_of_pos_left (by norm_num : 1 < (5 : ℝ)) Real.pi_pos)
  have h2 : 0 < Real.sin (2 * Real.pi / 5) := by
    apply Real.sin_pos_of_mem_Ioo
    constructor
    · exact div_pos (by positivity) (by norm_num)
    · exact (div_lt_iff₀ (by norm_num : 0 < (5 : ℝ))).mpr
        (calc (2 * π : ℝ) = π * 2 := by rw [mul_comm]
          _ < π * 5 := mul_lt_mul_of_pos_left (by norm_num : 2 < (5 : ℝ)) Real.pi_pos)
  rw [Complex.norm_real, norm_of_nonneg (le_of_lt hR)]
  field_simp
  norm_num
  rw [abs_of_nonneg (le_of_lt h2), abs_of_nonneg (le_of_lt h1)]
  rw [mul_div_assoc, mul_div_assoc, Real.sin_two_mul (Real.pi / 5)]
  field_simp [ne_of_gt h1]
  rw [cos_pi_div_five]
  ring

end

end EuclideanGeometry

