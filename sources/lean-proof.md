# The Lean proof

This file compares the written proof, `proof.md`, with the Lean library. All names are in the
namespace `LinearConstraintsConnectedFibresAllDrawings`, and all files named below are in the folder
of the same name. The one compared theorem, `linear_constraints_connected_fibres`, is proved in
`Main.lean`. It has no hypothesis taken from the literature.

Throughout, `T` is a triangulation of the disk with prescribed boundary `P`. From the last paragraph of
"Disk facts" in Section 1 on, `T` has no dividing edge and at least one interior vertex. Every
admissible pair in the compared theorem has this property, because `n ≥ k ≥ 1` there.

## Where the Lean proof takes another route

1. **Disk facts (Section 1).** Mathlib has no local homology of the plane that could be used here. The
   incidences of edges and triangles are proved with continuous logarithms. Let `ζ` be a chart of
   `|T|` onto the unit disk of `ℂ`, and `y` a point that goes to the open disk. Then `ζ - ζ(y)` has no
   continuous logarithm on a punctured neighbourhood of `y`, but it has one on every convex part of
   `|T|` that avoids `y` (`Log.lean`, `Cells.lean`, `Disk.lean`, `Pages.lean`). No classification of
   vertex links as cycles or paths is needed.
2. **Strict areas (Section 1).** The three disjoint paths, the flow argument that finds them and the
   expansion of the determinant are not used. Take a nonconstant affine function that vanishes at some interior point
   of `P`, and evaluate it at the vertices of a harmonic drawing. The maximum principle connects the
   vertices with positive values to the boundary, and likewise those with negative values. The
   separation property of an edge then gives opposite signs at the two apexes of an edge on which the
   function vanishes. That it vanishes on no whole triangle follows from a parity count of
   the triangles at one vertex and the connection of the triangles (`Signs.lean`).
3. **The homeomorphism (Section 1).** Angles are added over all triangles, seen from one point, as in
   the written proof. This count is also used at points on drawn edges and at drawn vertices, where it
   gives injectivity directly (`Angle.lean`, `Geo.lean`).
4. **A continuous choice of weights (Section 1).** The weights at an interior vertex are proportional
   to `exp ⟨w, d_j⟩`, where `d_j` are the vectors to its neighbours and `w` is the unique vector for
   which the weighted sum of the `d_j` is zero. The same minimization gives the weighted centre in
   Section 3 (`Tilt.lean`, `Embed.lean`).
5. **The face condition (Section 2).** Normal cones are replaced by limits of maximal faces along
   sequences or segments of functionals (`Faces.lean`, `Classify.lean`).
6. **The parallelogram (Section 3).** For each amount of mass at one corner the balancing amount at the
   other corner is solved for, and then the first amount. The written proof mentions this variant. The
   four directions are treated one after the other (`Boost.lean`, `Retarget.lean`).
7. **Caps (Section 5).** The direction `ν` comes from the separation of two disjoint compact convex
   sets, the two maximal faces, and a compactness argument, not from closest points of two caps
   (`Caps.lean`).
8. **Short guide paths (Section 6).** In a drawing, a path that ascends in the direction from `v_j` to
   `v_i` leads from `v_i` to the boundary. It replaces the detour through the link of `v_j`
   (`Winding.lean`).
9. **Triangulations with many twists (Sections 7 and 8).** The completion of prescribed triangles, the
   rectangular rings, and the splitting of dividing edges are not used. The disk is built from the cone
   over the boundary by inserting vertices into triangles only. A chain of `4 (N - 1)` vertices, each
   inserted into the triangle of the three before it, is drawn as a spiral around the segment from
   `v_j` to `v_i`. Let `ℓ` be the line through these two points. Looking from `v_j` towards `v_i`, we
   start with the boundary vertices `z₁` on the left of `ℓ` and `z₂` on the right. We may prescribe the
   sides of the new vertices provided no three consecutive vertices in the sequence beginning with
   `z₁, z₂` lie on the same side. The turn of the spiral around `v_j` is the change in the signed
   angle in `(-π, π]` from the direction of `v_i` to
   the newest vertex, plus `2π` for each step from the left side to the right side. The chain is drawn in `N - 1`
   blocks of four steps, each starting on the right. In a fast block the side changes at every step, which
   gives two steps from left to right. A slow block has the sides right, left, left, right, which gives
   one. There are `a` fast blocks followed by slow ones, for `0 ≤ a < N`. The last turn, to the direction
   from `v_j` to `v_i`, cancels the angle of the newest vertex. With it the total turn increases by `2π`
   from `a` to `a + 1` whenever `a + 1 < N`. The disk has `k + 4 N - 3` interior
   vertices, which is at most `16 N + 4 + 4 k + m (m - 3) / 2`. Further vertices are inserted into
   triangles at the end, so that every larger number of interior vertices occurs too (`Spiral.lean`,
   `Insert.lean`, `Chain.lean`, `Twist.lean`, `Main.lean`). `proof.md` has only the bound `16 N + D`
   with `D = 4 + 4 k + m (m - 3) / 2`. The short chain is that of Proposition 14 of the companion paper.
10. **All polygons (Section 9).** The classification of Section 2 is applied to one triangle, which
    excludes case (iv), and further triangles are used for rank one only (`AllPolygons.lean`).

## Each step of the written proof

"Proved" means that the named theorems prove the step as it is written. "Replaced" means that Lean
proves something else that does the same work, and the row says what.

### Section 1: from an abstract disk to harmonic drawings

| Step | Status | Lean |
|---|---|---|
| The complex is pure of dimension two | proved, by argument 1 | `exists_triangle`: every face is contained in a face with three vertices. `card_le_three`: no face has more than three (`Disk.lean`). |
| An edge off the boundary is in exactly two triangles, a boundary edge in exactly one | proved, by argument 1 | `exists_apex`, `exists_second_apex`, `page_le_two`, `page_boundary` (`Pages.lean`). For `T`: `exists_tri_of_adj`, `exists_second`, `apex_eq`, `apex_unique` in the namespace `TriangulatedDisk` (`Combi.lean`). |
| The link of an interior vertex is a cycle, that of a boundary vertex a path | replaced | Not proved. The later steps use other facts: `TriangulatedDisk.separation` (`Combi.lean`) for the strict areas, `OrientedDrawing.vertex_sum` (`Geo.lean`), by which the angles at a drawn interior vertex add up to at least `2π`, and `exists_neighbour` (`Embed.lean`), by which every open half-plane at a drawn interior vertex contains a neighbour. |
| Triangles are connected through edges | proved, by argument 1 | `triangles_connected` (`Pages.lean`), `TriangulatedDisk.tri_connected` (`Combi.lean`): a nonempty family of triangles that is closed under passing through edges off the boundary contains all of them. |
| Every triangle contains an interior vertex, every boundary vertex has an interior neighbour | proved | `TriangulatedDisk.exists_interior` and `TriangulatedDisk.boundary_apex`: the triangle over a boundary edge has an interior apex (`Combi.lean`). |
| The graph on the interior vertices is connected | proved | `TriangulatedDisk.interior_connected` (`Combi.lean`). |
| Minimum principle, uniqueness and existence of harmonic extensions, `H = (1-Q)⁻¹ C` | proved | `Harmonic.le_of_boundary` bounds a harmonic function above by any upper bound of its boundary values, and `Harmonic.lt_of_boundary` does so strictly at the interior vertices if some boundary value is below the bound. The minimum principle is these two for the negated function, which is harmonic by `Harmonic.neg`. The extension uses `Harmonic.unique`, `isUnit_walkMatrix`, the definition `hit`, and `harmonic_extend` (`Harmonic.lean`). |
| The rows of `H` are strictly positive with sum one and depend continuously on the walk | proved | `hit_pos`, `hit_sum`, `continuous_hit` (`Harmonic.lean`). |
| Remark that `H` is the absorption matrix of a random walk | not used | The Lean proof never refers to random walks. |
| Three disjoint paths from a triangle to noncollinear boundary points, and their cyclic order | replaced, see 2 | `TriangulatedDisk.separation` (`Combi.lean`) and, for a nonconstant affine function that vanishes at an interior point of `P`, `reach_pos`, `reach_neg`, `not_escape` (`Signs.lean`). |
| All interior images are interior points of `P` | proved | `harmonicPos_mem` (`Harmonic.lean`). |
| Strict positivity of all triangle areas by a determinant expansion | replaced, see 2 | `no_zero_triangle`, `opposite_signs`, `drawn_nondegenerate`, `drawn_opposite`, `drawn_boundary` (`Signs.lean`): the drawn triangles are nondegenerate, the two at an edge lie on opposite sides, and the one at a boundary edge lies on the side of `P`. `harmonic_oriented` (`Embed.lean`) concludes that the counterclockwise triangles contain every face and are matched along the edges off the boundary. |
| Positive triangles, prescribed boundary and interior vertices in the interior give a homeomorphism onto `P` | proved, see 3 | `OrientedDrawing.triSum_triAngle`, `OrientedDrawing.surjOn_interior`, `OrientedDrawing.injOn_interior`, `OrientedDrawing.mem_interior_iff`, `OrientedDrawing.bijOn`, `OrientedDrawing.exists_homeo` (`Geo.lean`). |
| The embedding statement for harmonic positions | proved | `harmonicPos_mem_drawingSpace` (`Embed.lean`). |
| Remark on a planar source triangulation | not used | The embedding statement is proved for the abstract complex. |
| A continuous positive walk `q(x)` with `D(q(x)) = x` | proved, by argument 4 | `exists_weights` (`Embed.lean`), from `exists_neighbour` (`Embed.lean`) and `exists_weights_zero` (`Tilt.lean`). |
| The drawing space is nonempty, and `K(x,y,t)` joins any two drawings and is constant for `x = y` | proved | `drawingSpace_nonempty` (`Embed.lean`), `convex_isWalk` (`Harmonic.lean`), `exists_paths` (`Fibres.lean`). |

### Section 2: the face condition

| Step | Status | Lean |
|---|---|---|
| A common point of maximal faces gives a common corner | replaced | Inside the proof of `exists_retarget` (`Retarget.lean`): a common point gives a common listed boundary point, which may be a mark. |
| Normal cones of corners and the normals of sides | replaced | `mem_sideNormal`, `mem_sideNormal_next`: both ends of a side maximize its normal. `exists_exposing`: some vector has a single maximizer (`Faces.lean`). |
| If all sides are parallel to two lines, then `P` is a parallelogram | proved | `exists_corner` finds a point that maximizes two independent vectors when every side normal is parallel to one of them, and `exists_squareCoordinates` gives the square coordinates from four such points (`Faces.lean`). |
| (c) implies (d) in ranks zero and one | proved | `fourCases_of_commonMaxFaces` (`Classify.lean`). |
| Under (c), a surjective projection gives (iii) or (iv) | proved, see 5 | `fourCases_of_surjective` (`Classify.lean`). That each `A_l` has the side normals as eigenvectors with nonnegative eigenvalues is shown with common maximizers of perturbed tuples and their limits. |
| Under (c), all projections of rank at most one, and `r ≥ 2`, give (iv) | proved, see 5 | `fourCases_of_lines` and `fourCases_box` (`Classify.lean`). |
| (d) implies (c) | proved | `commonMaxFaces_of_fourCases` (`Classify.lean`). |
| (c) and (d) are equivalent | proved | `commonMaxFaces_iff` (`Classify.lean`). |

### Section 3: changing the data

| Step | Status | Lean |
|---|---|---|
| Boundary factors `t_b > 0` turn a walk into another walk, with formulas for the new matrix `H` and the new positions | replaced | `exists_walk_tilt` (`Harmonic.lean`): some positive walk has the positions given by the formula. A formula for its matrix `H` is not stated. `wmean_mem_drawingSpace`, `wmean_one`, `continuous_wmean_family` (`Fibres.lean`): these positions form a drawing, are unchanged for unit factors, and depend continuously on the walk and the factors. |
| The inverse of a continuous family of strictly increasing functions is continuous | proved | `exists_continuous_inverse`, `exists_continuous_inverse_nonneg` (`Boost.lean`). |
| Scalar row | proved | `exists_boost` (`Boost.lean`), `raise_line`, `line_retarget` (`Retarget.lean`). Instead of the interval `(l_*, h_*)`, the targets are the values at tuples of interior points of `P`. |
| Weighted centre | proved | `log_expSum_growth`, `exists_continuous_critical`, `exists_tilt` (`Tilt.lean`), `centre_retarget` (`Retarget.lean`). Strict convexity is used as a strict gradient inequality, `log_expSum_gradient`, not as a second derivative. |
| Independent coordinates of a parallelogram | proved, see 6 | `exists_step` (`Boost.lean`), `raise_box`, `box_corner`, `box_retarget` (`Retarget.lean`). |
| Passing to the output space | proved | `coefficientTuple_spec`, `exists_functional`, `eq_of_rowSpace`, `exists_retarget` (`Retarget.lean`). Two tuples with the same values of all functionals in the row space have the same image under `L`. This replaces the injective map `M`. The exact ranges of the three reduced maps are not used, because every point of `B` is the value of `L` at a tuple of interior points. |
| The map `R` with `E(R(x,z)) = z` and `R(x,E(x)) = x` | proved | `retargeting_of_weights`, `exists_retargeting` (`Fibres.lean`). |

### Section 4: topological consequences

| Step | Status | Lean |
|---|---|---|
| Section, surjectivity onto `B`, Hurewicz fibration | proved | `Retargeting.continuous_sec`, `Retargeting.E_sec`, `Retargeting.fibration` (`Fibres.lean`). |
| Strong deformation retraction onto the section that preserves `E` | proved | `Retargeting.isSDR`, `Retargeting.E_defo` (`Fibres.lean`). |
| Strong deformation retraction of `E⁻¹(S)` onto `σ(S)` for every subset `S` of `B` | proved | `Retargeting.exists_SDR_preimage` (`Fibres.lean`). Its proof restricts the deformation of the previous row, which keeps `E` constant by `Retargeting.E_defo`. Its statement gives the retraction only. |
| `B` is convex, and preimages of convex sets are empty or contractible | proved | `convex_constraintBase`, `Retargeting.contractible` (`Fibres.lean`). |

### Section 5: failure of the face condition

| Step | Status | Lean |
|---|---|---|
| Some tuple of `U` has two disjoint maximal faces | proved | `opposite_disjoint`, `exists_disjoint_faces` (`Caps.lean`). For three maximal faces that meet pairwise and have no common point, the negated tuple is used as in the written proof, without the cyclic order of the sides. |
| Two disjoint caps and the direction `ν` | replaced, see 7 | `exists_caps` (`Caps.lean`): if the maximal faces of two functionals are disjoint, there are a unit vector `ν` and an `ε > 0` such that `⟨ν, p - q⟩ > 0` for all points `p`, `q` of `P` at which the deficits of the first and of the second functional are below `ε`. |
| The total deficit `Δ` depends on `L(z)` only and bounds each deficit | proved | `exists_functional` (`Retarget.lean`), `deficit_eq`, `le_deficit` (`Caps.lean`). |
| The tuple `y⁰`, the rectangle `Q(1)`, the triangles `T_l*` and the open set `O` | replaced, see 9 | `exists_twisted` (`Twist.lean`) gives a nonempty open set `O` of tuples of interior points with deficit below `ε`. It uses `exists_base` (`Chain.lean`) for the positions of the other vertices, near listed points of the maximal faces, and `exists_segment` (`Twist.lean`) for those of `v_i` and `v_j`. `O` is not a product of triangles. |
| `W = L(O)` is nonempty and relatively open, and `ν` separates `v_i` and `v_j` over `W` | proved | `exists_open_image`, `exists_failure` (`Main.lean`). |

### Section 6: the winding function

| Step | Status | Lean |
|---|---|---|
| `x_{v_j}` is on no guide segment | proved | `vertex_not_mem_segment`, `guide_not_mem` (`Winding.lean`). |
| Continuity of the turns and of both end angles | proved | `continuousAt_signedAngle`, `sideNormal_pos`, `continuous_lift`, `winding_continuousOn` (`Winding.lean`). |
| `J_g` has integer values | proved | `exp_lift`, `winding_int` (`Winding.lean`). |
| Two guides give functions that differ by a constant | proved | `winding_sub` (`Winding.lean`), from `exists_paths` (`Fibres.lean`) and `const_of_int` (`Winding.lean`). |
| A guide with at most `n - 1` edges | proved, see 8 | `exists_ascending`, `exists_guide` (`Winding.lean`). |
| At most `n` values | proved | `encard_le_of_int`, `winding_encard` (`Winding.lean`). |
| Side normals exist at all boundary points | proved | `exists_sideNormals` (`Winding.lean`). |

### Sections 7 and 8: a disk admitting many twists

| Step | Status | Lean |
|---|---|---|
| Completion of prescribed segments and triangles to a triangulation | replaced, see 9 | `cone_pattern`, `cone_draws`: the cone over the boundary cycle. `Pattern.insert`, `Pattern.insert_draws`: inserting one vertex into a triangle, and extending a drawing by any point of the open drawn triangle (`Insert.lean`). |
| Rings, trapezoids and their two diagonals | replaced, see 9 | `exists_chain` (`Chain.lean`) for the inserted chain, and `slow_step`, `side_step`, `exists_sides` (`Spiral.lean`) for its drawings. |
| Splitting of dividing edges | not needed | The field `nodiv` of `Pattern` is kept by `Pattern.insert` (`Insert.lean`). |
| The triangulation has prescribed boundary, no dividing edge and at most `16 N + D` interior vertices | proved for the other disk | `Pattern.exists_admissible` (`Insert.lean`), `exists_twisted` (`Twist.lean`), which gives every number `n ≥ k + 4 N - 3` of interior vertices, with `exists_padding` (`Chain.lean`). The bound follows in `linear_constraints_connected_fibres` (`Main.lean`). |
| For every `y ∈ O` there are `N` drawings with the distinguished vertices at `y` | proved for the other disk | `exists_twisted` (`Twist.lean`). |
| The signed change `J_g(x^{a,y}) = J_g(x^{0,y}) - a` | replaced, see 9 | `angle_step`, `sides_turn`, `exists_spirals` (`Spiral.lean`): with the last turn to the direction from `v_j` to `v_i`, the turns of the spirals increase by `2π` from `a` to `a + 1`. `exists_twisted` (`Twist.lean`): the total turns along one guide path increase strictly with `a`. `winding_injective` (`Main.lean`): each winding function takes `N` different values at the `N` drawings. The differences are not computed. |
| `N` values give at least `N` components, and (b) implies (c) | proved | `le_components`, `linear_constraints_connected_fibres` (`Main.lean`). |

### Section 9: varying the polygon

| Step | Status | Lean |
|---|---|---|
| Nonzero entries of a tuple that are not positive multiples of each other have disjoint maximal faces on some polygon | proved | `exists_triangle_disjoint` (`AllPolygons.lean`). The polygon is always a triangle. |
| All tuples of `U` have the same weights | replaced, see 10 | `exists_centre` (`AllPolygons.lean`) applies `fourCases_of_commonMaxFaces` to one triangle. Case (iii) gives the weights at once, case (iv) is excluded by `not_squareCoordinates`, and case (ii) is treated with the previous row. |
| `L = A ∘ μ`, and the converse | proved | `exists_centre`, `commonMaxFaces_of_centre` (`AllPolygons.lean`). |
| One coordinate of each of two vertices on a parallelogram | proved | `exists_retargeting_box`, `Retargeting.fibration`, `Retargeting.contractible` (`Fibres.lean`). |
