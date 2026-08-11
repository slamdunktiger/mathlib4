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

/-- Helper: chord length from vertex 0 to vertex k. -/
lemma regularPolygon_chord_to_zero (n : ℕ) (R : ℝ) (hn : 0 < n) (hR : 0 ≤ R) (k : ℕ) (hk_pos : 0 < k) (hk_lt_n : k < n) :
    ‖regularPolygonVertex n R k - regularPolygonVertex n R 0‖ = 2 * R * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
  unfold regularPolygonVertex
  simp only [Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one]
  norm_cast
  rw [← mul_one (↑R : ℂ)]
  nth_rw 2 [← mul_one (↑R * 1 : ℂ)]
  rw [← mul_sub]
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul]
  have h_sin_nonneg : 0 ≤ Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
    apply Real.sin_nonneg_of_mem_Icc
    constructor
    · exact le_of_lt (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hk_pos)) (Nat.cast_pos.mpr hn))
    · have h_le : (k : ℕ) ≤ n := Nat.le_of_lt hk_lt_n
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h_le) Real.pi_nonneg)
  rw [norm_mul]
  field_simp
  rw [norm_of_nonneg h_sin_nonneg, Complex.norm_real, norm_of_nonneg hR]
  rw [norm_one (α := ℂ), norm_ofNat]
  ring

/-- The length of the chord joining two vertices `i < j` of a regular `n`-gon
inscribed in a circle of radius `R` is `2·R·sin(π·(j-i)/n)`. This generalizes
`regularPolygon_side_eq` (the case `i = 0`, `j = 1`). -/
theorem regularPolygon_chord_eq (n : ℕ) (R : ℝ) (hn : 0 < n) (hR : 0 ≤ R)
    (i j : ℕ) (hij : i < j) (hjn : j < n) :
    ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖ =
      2 * R * Real.sin (Real.pi * ((↑j - ↑i) : ℝ) / ↑n) := by
  have hk_pos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hk_lt_n : j - i < n := by omega
  set k := j - i with hk_def

  -- Cast bridge: ↑j - ↑i = ↑k as reals
  have h_cast : (↑j - ↑i : ℝ) = (k : ℝ) := by
    simp [hk_def, Nat.cast_sub (le_of_lt hij)]

  -- Helper gives chord-to-zero value
  have h_base : ‖regularPolygonVertex n R k - regularPolygonVertex n R 0‖
      = 2 * R * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
    exact regularPolygon_chord_to_zero n R hn hR k hk_pos hk_lt_n

  -- Main proof: rotational symmetry
  have h_rot : ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖
      = ‖regularPolygonVertex n R k - regularPolygonVertex n R 0‖ := by
    -- Both sides equal R * |exp(iθk) - 1|
    unfold regularPolygonVertex
    simp only [Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one]
    -- Factor out R: |R*z| = R*|z| when R ≥ 0
    have h_left : ‖↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
        - ↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
        = ↑R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
              - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖ := by
      norm_cast
      simp only [Complex.norm_mul]
    -- Factor: e^{iθj} - e^{iθi} = e^{iθi}(e^{iθk} - 1)
    have h_factor : Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
        - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
        = Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
          * (Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1) := by
      simp only [hk_def]
      have h_add : (2 * Real.pi / ↑n * ↑j : ℂ) = (2 * Real.pi / ↑n * ↑i : ℂ) + (2 * Real.pi / ↑n * ↑k : ℂ) := by
        simp only [hk_def]
        ring
      have h_diff : (2 * Real.pi / ↑n * ↑j : ℂ) - (2 * Real.pi / ↑n * ↑i : ℂ) = (2 * Real.pi / ↑n * ↑k : ℂ) := by
        simp only [hk_def]
        ring
      calc
        Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
            - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
            = Complex.exp (Complex.I * ((2 * Real.pi / ↑n * ↑i) + (2 * Real.pi / ↑n * ↑k)))
              - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i)) := by rw [h_add]
            _ = Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k))
              - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i)) := by
                rw [Complex.exp_add]
            _ = Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                * (Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1) := by ring
    -- Apply norm_mul
    have h_norm_factor : ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
        - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
        = ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
          * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1‖ := by
      rw [h_factor]
      simp only [Complex.norm_mul]
    -- Use |exp(iθi)| = 1
    have h_exp_norm : ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖ = 1 := by
      simp only [Complex.norm_exp_I_mul_ofReal]
    -- Left side = R * |exp(iθk) - 1|
    have h_left_final : ‖↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
        - ↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
        = ↑R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1‖ := by
      calc
        ‖↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
            - ↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
            = ↑R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
                  - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖ := h_left
        _ = ↑R * (‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
                  * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1‖) := by
            rw [h_norm_factor]
        _ = ↑R * (1 * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1‖) := by
            simp only [h_exp_norm]
        _ = ↑R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1‖ := by simp
    -- Right side = R * |exp(iθk) - 1|
    have h_right : ‖↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - ↑R‖
        = ↑R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1‖ := by
      have h_sub : ↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - ↑R
          = ↑R * (Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1) := by
        ring
      rw [h_sub]
      norm_cast
      simp only [Complex.norm_mul]
      simp only [norm_of_nonneg hR]
    -- Both equal
    calc
      ‖↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
          - ↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
          = ↑R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - 1‖ := h_left_final
      _ = ‖↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑k)) - ↑R‖ := by
          rw [h_right.symm]

  calc
    ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖
      = ‖regularPolygonVertex n R k - regularPolygonVertex n R 0‖ := h_rot
    _ = 2 * R * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by rw [h_base]
    _ = 2 * R * Real.sin (Real.pi * ((↑j - ↑i) : ℝ) / ↑n) := by
        simp only [h_cast.symm]

end
end EuclideanGeometry
