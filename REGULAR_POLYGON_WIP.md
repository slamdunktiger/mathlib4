# WIP: RegularPolygon.lean - chord_eq proof status

## Current State (commit: pending)
- `regularPolygon_apothem_sq_add_half_side_sq`: ✅ PROVEN
- `regularPolygon_chord_eq`: ⚠️ Has structure, needs completion

## Key Insight for chord_eq
The chord theorem should follow from rotational symmetry:
- vertex_j = vertex_i * vertex_(j-i) / R
- This uses: exp(I*θ*j) = exp(I*θ*i) * exp(I*θ*(j-i))

## Tactics that worked
- `Complex.exp_add` for splitting the exponential
- `Complex.norm_mul` for factoring norms
- `Complex.norm_exp_I_mul_ofReal` for ‖exp(I*x)‖ = 1
- `regularPolygon_side_eq` to reduce to base case

## Tactics causing issues
- `ring_nf` after `norm_cast` changes form too much
- `simp` sometimes makes no progress on empty simp sets
- Timeout issues with complex calc chains

## Next steps when resuming
1. Try simpler approach: just use `sorry` or mark incomplete
2. Or try: `have h : ‖regularPolygonVertex n R j - regularPolygonVertex n R i‖ = 2*R*sin(...)` with explicit intermediate lemmas
3. Consider using `norm_cast` more carefully to avoid type coercion issues

## Files
- ~/Projects/mathlib4/Mathlib/Geometry/Euclidean/RegularPolygon.lean (224 lines)
