# Connected fibres of linear constraints on disk drawings (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Let `P` be a compact convex polygon with nonempty interior. Its `m` boundary points are its corners and
possibly further marked points of its sides. A triangulated disk `T` has *prescribed boundary* `P` if its
boundary cycle is identified with these points in their cyclic order. Its other vertices are the
*interior vertices*, and `n` is their number. A *dividing edge* is an edge off the boundary cycle with both
ends on it. A *drawing* of `T` places the interior vertices at interior points of `P` such that the
simplexwise affine map is a homeomorphism of `T` onto `P`.

Fix `k, s ≥ 1` and a linear map `L : (ℝ²)^k → ℝ^s`. An *admissible pair* `(T, v)` is a triangulated disk `T`
with prescribed boundary `P`, no dividing edge and `n ≥ k`, together with `k` distinct interior vertices
`v_1, …, v_k`. For a drawing `x` put `E(x) = L(x_{v_1}, …, x_{v_k})`. The *row space* `U` of `L` is spanned by
the coefficient tuples `(u_1, …, u_k)` of its components `z ↦ ∑ ⟨u_l, z_l⟩`. The *maximal face* of a
vector `u` is the set of points of `P` at which `⟨u, ·⟩` is largest.

## Scope and Verified Claims

`linear_constraints_connected_fibres` has five parts.

1. **Four equivalent conditions.** (a) For every admissible pair, the preimage under `E` of every convex set
   is empty or contractible. (b) For every admissible pair, every fibre of `E` is empty or connected.
   (c) For every tuple in `U`, the maximal faces of its `k` entries have a common point. (d) `U` is in one of
   four explicit cases: it is zero; it is a line, the maximal faces of the nonzero entries of a
   generator have a common point, and so do the maximal faces of their negatives; it consists of the tuples
   `(m_1 u, …, m_k u)` for fixed weights `m_l ≥ 0` of sum one; or `P` is a parallelogram with square
   coordinates `X, Y`, and `U` consists of the coefficient tuples of the linear combinations of
   `∑ a_l X(z_l)` and `∑ b_l Y(z_l)` for fixed weights `a_l, b_l ≥ 0`, each of sum one.
2. **When they hold.** Let `B` be the image under `L` of the tuples of interior points of `P`. For every
   admissible pair there is a continuous map `R`, defined for drawings `x` and `z ∈ B`, with
   `E(R(x, z)) = z` and `R(x, E(x)) = x`. The map `E` is a Hurewicz fibration onto `B` with a continuous
   section `σ`. The space of drawings strongly deformation retracts onto `σ(B)` while `E` stays constant, and for
   every subset `S` of `B` the preimage of `S` strongly deformation retracts onto `σ(S)`.
3. **When they fail.** There are `i ≠ j`, a unit vector `ν` and a nonempty relatively open subset `W` of the
   image of `L`, which depend only on `P` and `L`, such that `⟨ν, x_{v_i} - x_{v_j}⟩ > 0` for every drawing `x`
   of every admissible pair with `E(x) ∈ W`. A *guide path* is an edge path from the boundary to `v_i` that
   avoids `v_j`. Its *winding function* is an angle count of the turns of the drawn path around the position
   of `v_j`. It depends on the choice of an angle of `ν` and of a side normal at each boundary point, and the
   following holds for every such choice. On the drawings with this inequality it is continuous, has integer
   values and takes at most `n` values, and two guide paths give functions that differ by a constant. For every
   `N ≥ 1` there is one admissible pair with `n ≤ 16 N + 4 + 4 k + m (m - 3) / 2` such that, for all `c ∈ W`,
   the fibre `E⁻¹(c)` has at least `N` connected components and each winding function takes at least `N`
   values on it. Fewer vertices are enough, and every larger number occurs: `W = L(O)` for one nonempty
   open set `O` of tuples of interior points of `P` such that, for all `N ≥ 1` and `n ≥ k + 4 N - 3`, some
   admissible pair with exactly `n` interior vertices has the same property for all `c ∈ W`, and every
   `y ∈ O` has `N` drawings `x` with `x_{v_l} = y_l` for all `l`, at which each winding function takes `N`
   different values.
4. **All polygons.** Condition (c) holds for `L` and every polygon exactly when `L` is a linear map composed
   with one weighted centre `z ↦ ∑ m_l z_l`, with `m_l ≥ 0` and `∑ m_l = 1`.
5. **Parallelograms.** If affine coordinates `X, Y` carry `P` bijectively onto `[0,1]²`, then for every
   triangulated disk `T` with prescribed boundary `P` and no dividing edge, and any two distinct interior
   vertices `v, w`, the map `x ↦ (X(x_v), Y(x_w))` is a Hurewicz fibration of the space of drawings onto
   `(0,1)²` with contractible fibres.

The library imported by `Solution.lean` proves this one compared theorem without external hypotheses. It
has no `sorry` or `native_decide`, and the theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`. `Challenge.lean` states the theorem with one `sorry` placeholder for the comparator.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statement, the proof and the configuration for the
  comparator.
- `LinearConstraintsConnectedFibresAllDrawings/`: the library. The files below are in this folder.
- `Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Main.lean`: the theorem.
- `Log.lean`, `Cells.lean`, `Disk.lean`, `Pages.lean`, `Combi.lean`: continuous logarithms, and the edges and
  triangles of a triangulated disk.
- `Polygon.lean`: convex polygons with marked points.
- `Harmonic.lean`, `Signs.lean`, `Angle.lean`, `Geo.lean`, `Embed.lean`: for disks with no
  dividing edge and at least one interior vertex, the harmonic positions of the interior vertices for positive
  weights form a drawing, and every drawing arises in this way, with weights that depend continuously on it.
- `Tilt.lean`, `Boost.lean`, `Retarget.lean`, `Fibres.lean`: changing the data by boundary weights, and Parts 2
  and 5.
- `Faces.lean`, `Classify.lean`: the equivalence of (c) and (d).
- `Caps.lean`, `Winding.lean`: the direction `ν` and the winding functions of Part 3.
- `Spiral.lean`, `Insert.lean`, `Chain.lean`, `Twist.lean`: the triangulations with many components.
- `AllPolygons.lean`: Part 4.
- `Sanity.lean`, `Verify.lean`: tests of the definitions and hypotheses, and the printed axioms.

`sources/` has the informal statement, the written proof and a guide that compares it with the Lean proof.

## Prior Work and Antecedents

- **Yanwen Luo**, *"A note on graph drawings with star-shaped boundaries in the plane"* (`https://arxiv.org/abs/2204.10831`) — Theorem 4.1 and Conjecture 4.2. For a quadrilateral triangulated by straight segments with no extra boundary marks, Theorem 4.1 gives contractibility of the space of drawings fixing the boundary. For a quadrilateral that is not convex, the proof shows that the position of one vertex is a fibration of a space of drawings in a triangle. Part 2 of linear_constraints_connected_fibres, for k = 1 and L the identity, gives such a fibration for every convex polygon and every triangulation without dividing edge that has an interior vertex, by another argument. We distinguish Conjecture 4.2 for nonempty drawing spaces of star-shaped polygons without dividing edges from an assertion of existence for every abstract disk. The library treats convex polygons only.
- **Yanwen Luo**, *"Spaces of Geodesic Triangulations of Surfaces"* (`https://arxiv.org/abs/1910.03070`) — 2019 preprint, Section 2.1 and Theorem 3.5. For a given straight-line triangulation of a convex polygon, Theorem 3.5 gives contractibility of the space of drawings fixing its boundary. Its proof interpolates between the weights of Tutte's method, with mean value coordinates as a continuous choice of weights. The library theorem exists_paths interpolates between weights in the same way, with another continuous choice (exists_weights). Parts 1 and 2 of linear_constraints_connected_fibres with k = 1 and L = 0 give the contractibility for every triangulation without dividing edge that has an interior vertex. Part 2 is needed because Part 1 allows an empty space, which the section in Part 2 excludes. Theorem 1.1, on polygons that are not convex, is not treated here.
- **W. T. Tutte**, *"How to Draw a Graph"* (`https://doi.org/10.1112/plms/s3-13.1.743`) — Proceedings of the London Mathematical Society s3-13 (1963), 743-767. Introduces the linear-system method for straight-line embeddings of 3-connected planar graphs with a fixed convex outer face. For triangulated disks with boundary prescribed by a convex polygon, no dividing edge and at least one interior vertex, the library adapts this linear-system construction in its weighted form (walkMatrix, hit and harmonicPos): harmonicPos_mem_drawingSpace proves directly from the abstract complex that the solution for positive weights on all neighbours of each interior vertex, zero elsewhere and summing to one at each interior vertex, gives a drawing, and exists_paths applies harmonicPos to linearly interpolated weights from exists_weights. Floater extended the method to positive-weight convex combination mappings of triangulations with marked convex boundaries, which the companion paper invokes. The article was not read. We use the method as quoted in Luo (2019 preprint, arXiv:1910.03070), Section 2.1.
- **Michael S. Floater**, *"One-to-one piecewise linear mappings over triangulations"* (`https://doi.org/10.1090/S0025-5718-02-01466-7`) — Mathematics of Computation 72 (2003), 685-696; Theorem 4.1 and Theorem 6.1. Theorem 4.1 says that a piecewise linear map of a triangulation without dividing edges is one-to-one if it maps the boundary homeomorphically to the boundary of a convex region and every interior vertex is a convex combination of its neighbours with positive weights. Theorem 6.1 allows dividing edges that are not mapped into the boundary. The companion paper applies Theorem 6.1 to a triangulation without dividing edge. The harmonic embedding theorem harmonicPos_mem_drawingSpace assumes that there is no dividing edge, and proves the conclusion of Theorem 4.1 by another argument, for triangulated disks without dividing edge that have an interior vertex and boundary prescribed by a convex polygon, starting from the abstract complex. We use the theorem numbers in the full text on Floater's website, https://www.mn.uio.no/math/english/people/aca/michaelf/papers/one-to-one.pdf. We did not compare the numbering with the journal version.
- **István Fáry**, *"On straight line representation of planar graphs"* (`https://zbmath.org/3047038`) — Acta Scientiarum Mathematicarum (Szeged) 11 (1948), 229-233; http://acta.bibl.u-szeged.hu/13574/. Every simple planar graph admits a straight-line drawing. The companion paper applies this to the doubled disk, then uses connectedness after deleting the vertices of each triangle to identify the faces before applying Floater's theorem. The library does not use it. It proves the embedding step by an argument of its own for the abstract complex, as harmonicPos_mem_drawingSpace, when the disk has no dividing edge and at least one interior vertex. The full text was read.
- **Michael S. Floater and Craig Gotsman**, *"How to morph tilings injectively"* (`https://doi.org/10.1016/S0377-0427(98)00202-7`) — Journal of Computational and Applied Mathematics 101 (1999), 117-129; Theorem 5.1. Joins two compatible tilings of a convex region with the same boundary by interpolating linearly between positive weights that give them. The library theorem exists_paths adapts this method to drawings of a triangulated disk in a convex polygon, with its own continuous choice of weights (exists_weights), when the disk has no dividing edge and at least one interior vertex. The full text was read in the author's copy on the page of the first author, https://www.mn.uio.no/math/english/people/aca/michaelf/papers/morph.pdf, which was not compared with the journal version.
- **Stewart S. Cairns**, *"Isotopic deformations of geodesic complexes on the 2-sphere and on the plane"* (`https://doi.org/10.2307/1969263`) — Annals of Mathematics 45 (1944), 207-217. For a given straight-line triangulation of a triangle, the space of drawings fixing the boundary is path-connected. Parts 1 and 2 of linear_constraints_connected_fibres with k = 1 and L = 0 give contractibility, hence path-connectedness, by another argument when there is an interior vertex and no dividing edge. The section in Part 2 shows that the space is not empty. The article was not read. This account follows arXiv:1910.03070.
- **Chung Wu Ho**, *"On certain homotopy properties of some spaces of linear and piecewise linear homeomorphisms. I"* (`https://doi.org/10.1090/S0002-9947-1973-0322891-3`) — Transactions of the American Mathematical Society 181 (1973), 213-233. For a given straight-line triangulation of a triangle, the space of drawings fixing the boundary is simply connected. Parts 1 and 2 of linear_constraints_connected_fibres with k = 1 and L = 0 give contractibility, hence simple connectedness, by another argument when there is an interior vertex and no dividing edge. The section in Part 2 shows that the space is not empty. The article was not read. This account follows arXiv:1910.03070.
- **Ethan D. Bloch, Robert Connelly and David W. Henderson**, *"The space of simplexwise linear homeomorphisms of a convex 2-disk"* (`https://doi.org/10.1016/0040-9383(84)90037-5`) — Topology 23 (1984), 161-175; main theorem, as stated in its zbMATH review. For a given straight-line triangulation of a convex polygon, the space of drawings fixing the boundary is homeomorphic to a Euclidean space. The present package does not prove this homeomorphism. It was read through this review only.
- **Jean Cerf**, *"About the Bloch-Connelly-Henderson Theorem on the simplexwise linear homeomorphisms of a convex 2-disk"* (`https://arxiv.org/abs/1910.00240`) — Theorem 2. For a given straight-line triangulation of a convex polygon, gives another proof that the space of drawings fixing the boundary is homeomorphic to a Euclidean space. The present package does not prove this homeomorphism.
- **R. H. Bing and Michael Starbird**, *"Linear isotopies in E^2"* (`https://doi.org/10.1090/S0002-9947-1978-0461510-7`) — Transactions of the American Mathematical Society 237 (1978), 205-222. For a given straight-line triangulation without dividing edges of a polygon whose kernel has nonempty interior, the space of drawings fixing the boundary is path-connected. The companion paper cites only this assertion, as background, and no proof uses it. The present package treats convex polygons only. The article was not read. This account follows arXiv:1910.03070.
- **Bao Lam**, *"Geodesic Triangulations of a Star-Shaped Polygon"* (`https://openresearch.okstate.edu/bitstreams/d50f4bd4-79ed-4bc5-aa5a-207ef8db4c35/download`) — MS thesis, Oklahoma State University, 2025. Studies how a drawing of a triangulated convex polygon moves when the weight of one edge between an interior and a boundary vertex varies, and derives a possible approach to strictly star-shaped polygons with one reflex vertex. An earlier reading for this project reports that the thesis also gives a trivial bundle for the projection to the position of one vertex of a triangulated triangle. Part 2 of linear_constraints_connected_fibres, for k = 1 and L the identity, gives a fibration with contractible fibres for one interior vertex in every convex polygon when there is no dividing edge. It does not state that the bundle is trivial. Only the abstract, at https://openalex.org/W7134019450, was read for the companion paper. The statement on the bundle is given as the earlier reading reports it.
- **Jeff Erickson and Patrick Lin**, *"Planar and Toroidal Morphs Made Easier"* (`https://arxiv.org/abs/2106.14086`) — Section 1.1.1 and Theorem 3.2. Theorem 3.2 constructs morphs between isomorphic convex planar drawings with the same convex outer face by changing weights, without imposing prescribed interior linear data. Section 1.1.1 summarizes how Michael S. Floater and Craig Gotsman join two convex drawings of a planar graph with the same outer face by interpolating linearly between weights that give them; the library adapts Floater and Gotsman's weight interpolation directly as exists_paths, while Erickson and Lin's bounded-step algorithm is a separate background comparison.
- **Vitaly Surazhsky and Craig Gotsman**, *"Controllable morphing of compatible planar triangulations"* (`https://doi.org/10.1145/502783.502784`) — ACM Transactions on Graphics 20 (2001), 203-231; abstract. Describes algorithms for morphing planar triangulations with identical convex boundaries through their matrices of weights. The article was read through its abstract only.
- **Yanwen Luo, Zhenghao Rao, Tianqi Wu and Xiaoping Zhu**, *"Spaces of Geodesic Triangulations Are Cells"* (`https://arxiv.org/abs/2204.10833`) — Theorems 1.1 and 1.3. Fix a triangulation of a connected closed orientable smooth surface with a smooth Riemannian metric of strictly negative Gaussian curvature. The space of embeddings of its graph in the given homotopy class with constant-speed geodesic edges is homeomorphic to Euclidean space of dimension twice the number of vertices.
- **Maurizio Patrignani**, *"On extending a partial straight-line drawing"* (`https://doi.org/10.1142/S0129054106004261`) — International Journal of Foundations of Computer Science 17 (2006), 1061-1069; abstract. Treats a neighbouring question: deciding whether a drawing with some prescribed vertices exists is NP-hard. The article was read through its abstract only.
- **Anna Lubiw, Tillmann Miltzow and Debajyoti Mondal**, *"The Complexity of Drawing a Graph in a Polygonal Region"* (`https://arxiv.org/abs/1802.06699`) — Theorems 1 and 2. Treats a neighbouring question: the complexity of drawing a graph in a polygonal region with some vertices fixed on its boundary.
- **Tamara Mchedlidze, Martin Nöllenburg and Ignaz Rutter**, *"Drawing Planar Graphs with a Prescribed Inner Face"* (`https://arxiv.org/abs/1308.3370`) — Theorem 3 and Corollary 1. Theorem 3 treats a simple cycle without exterior chords in a plane graph with fixed embedding. A convex drawing of the cycle without flat vertices extends to the graph exactly when every petal is realizable.
- **Oksana Firman, Tim Hegemann, Boris Klemz, Felix Klesen, Marie Diana Sieper, Alexander Wolff and Johannes Zink**, *"Morphing Graph Drawings in the Presence of Point Obstacles"* (`https://arxiv.org/abs/2311.14516`) — Theorem 1. Deciding whether two crossing-free straight-line drawings admit a crossing-free morph avoiding fixed point obstacles is NP-hard even for a connected plane graph with compatible obstacles when the endpoint drawings differ only in the positions of three vertices. Other vertices may move during the morph. The article is also doi:10.1016/j.jcss.2026.103755.
- **Jean Cerf**, *"A proof of Cairns' conjecture about geodesic triangulations of the 2-sphere"* (`https://arxiv.org/abs/2609.10586`) — arXiv preprint (2026); abstract. Treats a neighbouring question: the space of geodesic triangulations of the sphere, without constraints. The article was read through its abstract only.
- **Yanwen Luo, Tianqi Wu and Xiaoping Zhu**, *"The Deformation Space of Geodesic Triangulations and Generalized Tutte's Embedding Theorem"* (`https://arxiv.org/abs/2105.00612`) — Geometry & Topology 27 (2023), 3361-3385, main theorem in the arXiv text. Fix a triangulation of a connected closed orientable smooth surface with a smooth Riemannian metric of strictly negative Gaussian curvature. The space of embeddings of its graph in the given homotopy class with constant-speed geodesic edges is contractible. See also doi:10.2140/gt.2023.27.3361.
- **Yanwen Luo, Tianqi Wu and Xiaoping Zhu**, *"The Deformation Spaces of Geodesic Triangulations of Flat Tori"* (`https://arxiv.org/abs/2107.05159`) — Algebraic & Geometric Topology 24 (2024), 3605-3620; abstract. Treats a neighbouring question: the space of geodesic triangulations of a flat torus is homotopy equivalent to a torus. The article is also doi:10.2140/agt.2024.24.3605. The article was read through its abstract only.
- **Yanwen Luo, Tianqi Wu and Xiaoping Zhu**, *"The Deformation Space of Delaunay Triangulations of the Sphere"* (`https://arxiv.org/abs/2202.06402`) — Pacific Journal of Mathematics 323 (2023), 115-127; abstract. Treats another condition on the drawings. The abstract announces convex polygons for which the space of Delaunay geodesic triangulations is not connected. The article is also doi:10.2140/pjm.2023.323.115. The article was read through its abstract only.
- **Patrizio Angelini, Giordano Da Lozzo, Giuseppe Di Battista, Fabrizio Frati, Maurizio Patrignani and Vincenzo Roselli**, *"Morphing Planar Graph Drawings Optimally"* (`https://arxiv.org/abs/1402.4364`) — arXiv preprint (2014); abstract. Constructs morphs between planar straight-line drawings with a linear number of steps, without pinned vertices. The article was read through its abstract only.
- **Fidel Barrera-Cruz, Penny Haxell and Anna Lubiw**, *"Morphing Schnyder drawings of planar triangulations"* (`https://arxiv.org/abs/1411.6186`) — arXiv preprint (2014), weighted Schnyder drawings. Barrera-Cruz, Haxell and Lubiw construct morphs between Schnyder drawings of a planar triangulation on a small grid without prescribed interior pins. At a common scale the weighted drawings have the same outer triangle.
- **Giordano Da Lozzo, Giuseppe Di Battista, Fabrizio Frati, Maurizio Patrignani and Vincenzo Roselli**, *"Upward Planar Morphs"* (`https://arxiv.org/abs/1808.10826`) — arXiv preprint (2018); abstract. Constructs morphs that keep drawings of a directed graph upward. The condition concerns the direction of the edges. The article was read through its abstract only.
- **Jeff Erickson and Christian Howard**, *"Shelling and Sinking Graphs on the Sphere"* (`https://arxiv.org/abs/2504.05098`) — arXiv preprint (2025); abstract. Treats a neighbouring question: morphs of shortest-path triangulations of the sphere. The article was read through its abstract only.
- **Yanwen Luo and Yuan Luo**, *"Morphing Graphs on Hyperbolic Surfaces"* (`https://arxiv.org/abs/2607.21469`) — arXiv preprint (2026); abstract. Treats a neighbouring question: an algorithm for morphs of geometric graphs on hyperbolic surfaces. The article was read through its abstract only.

## Starting the spiral

In item 9 of `sources/lean-proof.md`, count consecutive triples from the boundary vertices
`z₁` (left) and `z₂` (right). The first two triples are `z₁, z₂, z₃` and `z₂, z₃, z₄` when
those vertices exist. If `z₃` is on the right, `z₄` must be on the left. This is the
condition on the side sequence in `exists_sides` in `Spiral.lean`.

## Corrections to the dated search log

In C11 the direct construction in Erickson and Lin (arXiv:2106.14086v3, §1.2) takes two isomorphic planar straight-line drawings with strictly convex faces and the same outer face. It interpolates dart weights one edge at a time in O(n) unidirectional morphing steps. Theorem 3.2 gives at most 3n - 9 steps for isomorphic convex planar drawings with n vertices and the same convex outer face. The extension to nonconvex faces in §3 uses intermediate convex drawings.

In the original search log, C13 omits hypotheses on the surface. Fix a triangulation of a connected closed orientable smooth surface with a smooth Riemannian metric of strictly negative Gaussian curvature. The space of embeddings of its graph in the given homotopy class with constant-speed geodesic edges is homeomorphic to Euclidean space of dimension twice the number of vertices.

In C17 of the original search log, the statement that “deciding whether an obstacle-avoiding planar morph exists is NP-hard” holds, but “even when only three vertices move” misstates the restriction in Theorem 1 of Firman et al. Only three vertices differ in position between the endpoint drawings. The other vertices may move and return to their starting positions during the morph. The restricted instances have a connected plane graph and compatible obstacles.

## Novelty

The equivalence of (a) to (d) and the lower bound on the number of components in Part 3 were not found in
the searches logged, which do not exclude an earlier source that they missed. For `L = 0`
Part 1, with the section in Part 2, which excludes the empty case, recovers known results on contractibility,
as listed above.

## Verification

```sh
lake exe cache get
lake build
lake env lean LinearConstraintsConnectedFibresAllDrawings/Verify.lean
```

`Verify.lean` prints the axioms of 531 declarations: the compared theorem and 530 other theorems of the library.

Companion page: https://mathdiscoveries.org/results/connected-fibres-linear-constraints-disk-drawings

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
