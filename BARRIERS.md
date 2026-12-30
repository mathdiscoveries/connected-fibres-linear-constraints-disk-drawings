# Formalization Status (`LinearConstraintsConnectedFibresAllDrawings`)

**Remaining barriers: none. The compared theorem has no external hypothesis.**

`Challenge.lean` is the specification and contains one proof placeholder. `Solution.lean` imports the proved
library. The library uses neither `sorry` nor `native_decide`, and `Verify.lean` reports only `propext`,
`Classical.choice` and `Quot.sound` for the 531 declarations that it lists, among them the compared theorem.

| # | Compared theorem | Status | Hypotheses |
|---|---|---|---|
| 1 | `linear_constraints_connected_fibres` | proved | none |

Mathlib has no classification of the edges and triangles of a triangulated disk, no embedding theorem for
harmonic drawings and no Hurewicz fibrations. The library proves what the theorem needs of the first two and
defines the third.

## Antecedents

"No external hypothesis" is a statement about the Lean code: no theorem of the literature is assumed in it. It
does not mean that the ideas have no source. These are the closest earlier results. `README.md` and
`formalization.yaml` have the full list and say what was read of each work.

- Yanwen Luo, arXiv:2204.10831, proof of Theorem 4.1: the position of one vertex is a fibration of a space of
  drawings in a triangle. Part 2 gives this for any convex polygon with no dividing edge in the
  triangulation and at least one interior vertex.
- Bao Lam, *Geodesic Triangulations of a Star-Shaped Polygon*, master's thesis, Oklahoma State University, 2025
  (https://openalex.org/W7134019450): an earlier reading for this project reports that it gives a trivial bundle
  for the projection to the position of one vertex of a triangulated triangle. Only the abstract, which does not mention this, was read for the
  companion paper. Part 2 gives a fibration with contractible fibres for one interior vertex in any convex polygon with no dividing edge in the
  triangulation. It does not state that the bundle is trivial.
- Yanwen Luo, arXiv:1910.03070, Theorem 3.5: for a given straight-line triangulation of a convex polygon,
  the space of drawings fixing the boundary is contractible, by interpolation between weights. `exists_paths` interpolates in the same way, with
  another continuous choice of weights.
- W. T. Tutte, doi:10.1112/plms/s3-13.1.743: introduces the linear-system method for straight-line embeddings
  of 3-connected planar graphs with a fixed convex outer face (article not read; as reported in
  Yanwen Luo, arXiv:1910.03070). For triangulated disks with boundary prescribed by a convex polygon, no
  dividing edge and at least one interior vertex, the library adapts this linear-system construction in its
  weighted form (`walkMatrix`, `hit` and `harmonicPos`), uses it with interpolated weights in `exists_paths`,
  and proves directly from the abstract complex that the solution for positive weights on all neighbours of
  each interior vertex, zero elsewhere and summing to one at each interior vertex, gives a drawing
  (`harmonicPos_mem_drawingSpace`). Floater extended the method to positive-weight triangulations with
  marked convex boundaries, which the companion paper invokes; the library assumes neither result.
- Michael S. Floater, doi:10.1090/S0025-5718-02-01466-7, Theorems 4.1 and 6.1: positive weights and a homeomorphism
  of the boundary onto a convex polygon boundary give an injective map if no dividing edge maps into that
  boundary. The numbering follows `one-to-one.pdf` on Floater's website and was not checked against the journal version.
  The companion paper cites Theorem 6.1. The library does not assume it and proves
  what it needs as `harmonicPos_mem_drawingSpace`, for disks with no dividing edge and at least one interior
  vertex.
- István Fáry, Acta Scientiarum Mathematicarum (Szeged) 11 (1948), 229-233: simple planar graphs admit straight-line
  drawings. The companion paper, unlike `sources/proof.md`, draws the doubled disk and identifies its faces by connectedness of the vertices
  off each triangle. The copy avoiding the outer face gives the required plane triangulation. The library needs no such drawing and proves the embedding for the abstract
  complex.
- Michael S. Floater and Craig Gotsman, doi:10.1016/S0377-0427(98)00202-7: Theorem 5.1 joins two
  compatible tilings of a convex region with the same boundary by interpolating between their weights. `exists_paths` adapts this
  method. The theorem number follows `morph.pdf` on Floater's website and was not checked against the journal version.

## Outside the compared statement

- Triangulations with a dividing edge are not treated.
- When condition (c) fails, a particular admissible pair may still have only connected fibres. The theorem gives
  disconnected fibres for suitable admissible pairs over one relatively open set of data. It does not say
  for which other data they occur.
- The bound by `n` is on the number of values of a winding function. No upper bound on the number of
  components of a fibre is given.
- When condition (c) fails, there is one nonempty relatively open set of data in the image of `L` such that, for each
  `N ≥ 1` and each `n ≥ k + 4 N - 3`, some admissible pair with exactly `n` interior vertices has at least `N` connected
  components in every fibre over that set. The count `k + 4 N - 3` is not claimed to be the least possible. The shipped `sources/proof.md`
  has only the larger bound `16 N + 4 + 4 k + m (m - 3) / 2`, which the compared theorem states as well. The short
  chain is Proposition 14 of the companion paper.
