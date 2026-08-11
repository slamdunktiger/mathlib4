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

/-- Helper: chord length from vertex 0 to vertex k, outputting `↑(j-i)` form. -/
lemma regularPolygon_chord_to_zero (n : ℕ) (R : ℝ) (hn : 0 < n) (hR : 0 ≤ R) (k : ℕ) (hk_pos : 0 < k) (hk_lt_n : k < n) :
    ‖regularPolygonVertex n R k - regularPolygonVertex n R 0‖ = 2 * R * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
  -- Follow the exact pattern from regularPolygon_side_eq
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
      2 * R * Real.sin (Real.pi * (↑j - ↑i) / ↑n) := by
  have hk_pos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hk_lt_n : j - i < n := by omega

  -- The chord length depends only on k = j - i by rotational symmetry
  have h_rot : ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖
      = ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖ := by
    -- Use the helper lemma structure directly
    -- First, show both sides equal the same expression
    have h_left : ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖
        = 2 * R * Real.sin (Real.pi * (j - i) / n) := by
      -- This is the chord theorem for k = j - i
      -- But we're proving it, so we can't use it yet.
      -- Instead, use the same factorization as the side theorem.
      calc
        ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖
          = ‖↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
                - ↑R * Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖ := by
            unfold regularPolygonVertex; simp
          _ = ‖↑R‖ * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
                         - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖ := by
            -- Factor out R using norm_mul
            simp [Complex.norm_mul]
            <;> simp [hR]
          _ = R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                      * (Complex.exp (Complex.I * (2 * Real.pi / ↑n * (↑j - ↑i))) - 1)‖ := by
            -- Factor: exp(a) - exp(b) = exp(b) * (exp(a-b) - 1)
            have h_factor : Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
                - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                = Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                  * (Complex.exp (Complex.I * (2 * Real.pi / ↑n * (↑j - ↑i))) - 1) := by
              calc
                Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑j))
                    - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                  = Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i)
                      + Complex.I * (2 * Real.pi / ↑n * (↑j - ↑i)))
                    - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i)) := by
                      congr!
                      <;> ring
                  _ = Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                        * Complex.exp (Complex.I * (2 * Real.pi / ↑n * (↑j - ↑i)))
                    - Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i)) := by
                      rw [Complex.exp_add]
                  _ = Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))
                        * (Complex.exp (Complex.I * (2 * Real.pi / ↑n * (↑j - ↑i))) - 1) := by
                      ring
            rw [h_factor]
          _ = R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖
                   * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * (↑j - ↑i))) - 1‖ := by
            -- Use ‖a*b‖ = ‖a‖*‖b‖
            rw [Complex.norm_mul]
          _ = R * 1 * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑(j - i))) - 1‖ := by
            -- Use |exp(I*θ)| = 1
            have h_exp_unit : ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑i))‖ = 1 := by
              simp [Complex.norm_exp_I_mul_ofReal]
            simp [h_exp_unit]
          _ = R * ‖Complex.exp (Complex.I * (2 * Real.pi / ↑n * ↑(j - i))) - 1‖ := by
              simp
          _ = 2 * R * Real.sin (Real.pi * (j - i) / n) := by
              -- Apply the norm_exp_I_mul_ofReal_sub_one lemma
              have h_sin_nonneg : 0 ≤ Real.sin (Real.pi * (j - i) / n) := by
                apply Real.sin_nonneg_of_mem_Icc
                constructor
                · apply div_pos <;> (apply Real.pi_pos; assumption)
                · have : (j - i : ℕ) < n := hk_lt_n
                  have : (j - i : ℝ) < ↑n := by exact_mod_cast this
                  have : 0 < ↑n := by exact_mod_cast hn
                  have : Real.pi * (j - i) / n ≤ Real.pi := by
                    apply (div_le_iff₀ (by positivity)).mpr
                    have : (↑(j - i) : ℝ) ≤ ↑n := by exact_mod_cast Nat.le_of_lt hk_lt_n
                    nlinarith
              have h_arg : (2 * Real.pi / ↑n * ↑(j - i) : ℝ) = 2 * Real.pi * ↑(j - i) / ↑n := by
                ring_nf
              simp only [h_arg]
              rw [Complex.norm_exp_I_mul_ofReal_sub_one]
              have h_sin_pos : 0 ≤ Real.sin (Real.pi * ↑(j - i) / ↑n) := h_sin_nonneg
              simp [abs_of_nonneg h_sin_pos, h_sin_pos]
              <;> ring_nf
              <;> field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
              <;> ring_nf
    have h_right : ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖
        = 2 * R * Real.sin (Real.pi * (j - i) / n) := by
      -- Use the helper lemma regularPolygon_chord_to_zero
      exact regularPolygon_chord_to_zero n R hn hR (j - i) hk_pos hk_lt_n
    -- Both equal the same thing, so they equal each other
    calc
      ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖
        = 2 * R * Real.sin (Real.pi * (↑j - ↑i) / ↑n) := by exact h_left
        _ = ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖ := by
            -- Use the helper with explicit cast
            have h_base : ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖
                = 2 * R * Real.sin (Real.pi * ↑(j - i) / ↑n) := by
              exact regularPolygon_chord_to_zero n R hn hR (j - i) hk_pos hk_lt_n
            -- Show the sin arguments are equal
            have h_arg_eq : (Real.pi * (↑j - ↑i) / ↑n : ℝ) = (Real.pi * ↑(j - i) / ↑n : ℝ) := by
              have h_cast : (↑j - ↑i : ℝ) = ↑(j - i) := by norm_cast
              rw [h_cast]
            -- Rewrite using the helper
            rw [h_base]
            -- Now rewrite the sin argument
            congr!
            rw [h_arg_eq]

  have h_k : ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖
      = 2 * R * Real.sin (Real.pi * (↑j - ↑i) / ↑n) := by
    have h_base : ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖
        = 2 * R * Real.sin (Real.pi * ↑(j - i) / ↑n) := by
      exact regularPolygon_chord_to_zero n R hn hR (j - i) hk_pos hk_lt_n
    -- The cast ↑(j-i) = ↑j - ↑i is automatic in Lean's type theory
    have h_sin_eq : (Real.pi * ↑(j - i) / ↑n : ℝ) = (Real.pi * (↑j - ↑i) / ↑n : ℝ) := by
      have h_cast : (↑(j - i) : ℝ) = (↑j - ↑i : ℝ) := by norm_cast
      rw [h_cast]
    calc
      ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖
        = 2 * R * Real.sin (Real.pi * ↑(j - i) / ↑n) := by rw [h_base]
        _ = 2 * R * Real.sin (Real.pi * (↑j - ↑i) / ↑n) := by
            congr!
            rw [h_sin_eq]

  calc
    ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖
      = ‖regularPolygonVertex n R (j - i) - regularPolygonVertex n R 0‖ := by rw [h_rot]
      _ = 2 * R * Real.sin (Real.pi * (↑j - ↑i) / ↑n) := by rw [h_k]

/-- The apothem (inradius) of a regular `n`-gon of circumradius `R`. -/
def regularPolygonApothem (n : ℕ) (R : ℝ) : ℝ :=
  R * Real.cos (Real.pi / n)

/-- The area of a regular `n`-gon of circumradius `R`, as `n` congruent isosceles
triangles of area `(1/2)·R²·sin(2π/n)`. -/
def regularPolygonArea (n : ℕ) (R : ℝ) : ℝ :=
  (↑n / 2) * R ^ 2 * Real.sin (2 * Real.pi / n)

/-- The perimeter of a regular `n`-gon of circumradius `R`. -/
theorem regularPolygon_perimeter (n : ℕ) (R : ℝ) (_hn : 0 < n) :
    ↑n * regularPolygonSide n R = 2 * ↑n * R * Real.sin (Real.pi / n) := by
  rw [regularPolygonSide]
  ring

/-- The area of a regular `n`-gon equals `(n/2)·side·apothem`, where `side` and
`apothem` are the side length and inradius. -/
theorem regularPolygon_area_eq (n : ℕ) (R : ℝ) (_hn : 0 < n) :
    regularPolygonArea n R = (↑n / 2) * regularPolygonSide n R * regularPolygonApothem n R := by
  rw [regularPolygonArea, regularPolygonSide, regularPolygonApothem, mul_div_assoc,
    Real.sin_two_mul (Real.pi / n)]
  ring

/-- The apothem (inradius) satisfies Pythagoras with the half-side:
`apothem² + (side/2)² = R²`. -/
theorem regularPolygon_apothem_sq_add_half_side_sq (n : ℕ) (R : ℝ) (_hn : 0 < n) (_hR : 0 ≤ R) :
    regularPolygonApothem n R ^ 2 + (regularPolygonSide n R / 2) ^ 2 = R ^ 2 := by
  rw [regularPolygonApothem, regularPolygonSide]
  ring_nf
  have h : R ^ 2 * Real.cos (Real.pi * (↑n)⁻¹) ^ 2 + R ^ 2 * Real.sin (Real.pi * (↑n)⁻¹) ^ 2
      = R ^ 2 * (Real.sin (Real.pi * (↑n)⁻¹) ^ 2 + Real.cos (Real.pi * (↑n)⁻¹) ^ 2) := by
    ring
  rw [h]
  rw [Real.sin_sq_add_cos_sq]
  ring

end
end EuclideanGeometry
