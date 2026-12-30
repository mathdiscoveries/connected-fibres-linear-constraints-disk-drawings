/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Linear constraints with connected fibres for all drawings of triangulated disks

Fix a convex polygon `P` with a marked boundary, and linear data `L` on `k` points of the plane.
For a triangulated disk with its boundary fixed on `P`, no dividing edge and `k ≥ 1` distinct chosen
interior vertices, consider the straight-line drawings for which `L` takes a prescribed value at the
chosen vertices. The theorem below says for which `L` this set is empty or connected for every such
disk, every such choice of vertices and every prescribed value, and what happens for the other `L`.
This file states it, with every definition it needs.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

/-! ## 1. The polygon -/

/-- The Euclidean plane `ℝ²` with its standard inner product. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `det (q - p, r - p)`, twice the signed area of the triangle `p, q, r`. It is positive when
the three points turn counterclockwise. -/
def signedArea (p q r : Plane) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

/-- A compact convex polygon with nonempty interior, given by its boundary points
`p 0, …, p (m - 1)` in counterclockwise order: all its corners, and any finite number of further
points (marks) in the relative interiors of its sides. The polygon itself is the convex hull
`MarkedConvexPolygon.carrier`.

The points are distinct, no three of them taken in their order turn clockwise, and some three of
them are not collinear. A point listed inside the hull, or a mark listed out of order, would make
some three points turn clockwise. Three listed points of one side have signed area zero, so marks
are allowed. -/
structure MarkedConvexPolygon where
  /-- The number of boundary points, corners and marks together. -/
  m : ℕ
  /-- There are at least three boundary points. -/
  three_le : 3 ≤ m
  /-- The boundary points in counterclockwise order. -/
  p : Fin m → Plane
  /-- The boundary points are distinct. -/
  p_injective : Function.Injective p
  /-- No three boundary points, taken in their order, turn clockwise. -/
  counterclockwise : ∀ i j l : Fin m, i < j → j < l → 0 ≤ signedArea (p i) (p j) (p l)
  /-- The boundary points do not all lie on one line. -/
  not_collinear : ∃ i j l : Fin m, signedArea (p i) (p j) (p l) ≠ 0

/-- The index after `q` in the cyclic order of the boundary points, so the last one is followed
by the first. -/
def MarkedConvexPolygon.next (P : MarkedConvexPolygon) (q : Fin P.m) : Fin P.m :=
  ⟨(q.val + 1) % P.m, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.three_le)⟩

/-- The polygon `P` as a set: the convex hull of its boundary points. Its extreme points are the
corners. -/
def MarkedConvexPolygon.carrier (P : MarkedConvexPolygon) : Set Plane :=
  convexHull ℝ (Set.range P.p)

/-- The maximal face `F_P(u)`: the points of `P` at which `⟨u, ·⟩` attains its maximum over `P`.
The minimal face of `u` is `maxFace P (-u)`, and `maxFace P 0` is all of `P`. -/
def maxFace (P : MarkedConvexPolygon) (u : Plane) : Set Plane :=
  {p | p ∈ P.carrier ∧ ∀ q ∈ P.carrier, inner ℝ u q ≤ inner ℝ u p}

/-! ## 2. The linear constraints -/

/-- The coefficient tuple `(u_1, …, u_k)` of the component `a` of `L`: the vector `u_l` has the
two coordinates `L (e) a`, for `e` the tuple with a standard basis vector at place `l` and zero
elsewhere. So `L z a = ∑ l, ⟨u_l, z_l⟩`. -/
def coefficientTuple {k s : ℕ} (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) (a : Fin s) :
    Fin k → Plane :=
  fun l => WithLp.toLp 2 fun c : Fin 2 => L (Pi.single l (EuclideanSpace.single c 1)) a

/-- The row space `U ⊆ (ℝ²)^k` of `L`: the linear span of its `s` coefficient tuples. -/
def rowSpace {k s : ℕ} (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) :
    Submodule ℝ (Fin k → Plane) :=
  Submodule.span ℝ (Set.range (coefficientTuple L))

/-- Condition (c): for every tuple `(u_1, …, u_k)` in `U` the maximal faces
`F_P(u_1), …, F_P(u_k)` have a common point. -/
def CommonMaxFaces (P : MarkedConvexPolygon) {k : ℕ} (U : Submodule ℝ (Fin k → Plane)) : Prop :=
  ∀ u ∈ U, ∃ p : Plane, ∀ l, p ∈ maxFace P (u l)

/-- The linear part of an affine function `X : ℝ² → ℝ`: the vector `ξ` with
`X p - X q = ⟨ξ, p - q⟩` for all `p` and `q`. -/
def linearPart (X : Plane →ᵃ[ℝ] ℝ) : Plane :=
  WithLp.toLp 2 fun c : Fin 2 => X.linear (EuclideanSpace.single c 1)

/-- The affine functions `X` and `Y` are affine coordinates that carry `P` onto `[0,1]²`: the map
`p ↦ (X p, Y p)` is a bijection of `P` onto the unit square. Such a pair exists exactly when `P`
is a parallelogram, whatever its marks. -/
def SquareCoordinates (P : MarkedConvexPolygon) (X Y : Plane →ᵃ[ℝ] ℝ) : Prop :=
  Set.BijOn (fun p => (X p, Y p)) P.carrier (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

/-- Condition (d), a list of four cases for a subspace `U` of `(ℝ²)^k`.

* (i) `U` has dimension `0`.
* (ii) `U` has dimension `1` and a generator `u` such that the maximal faces of its nonzero
  entries have a common point, and so have the minimal faces of its nonzero entries.
* (iii) `U` has dimension `2` and consists of the tuples `(w_1 v, …, w_k v)` with `v ∈ ℝ²`, for
  nonnegative weights `w_l` with sum one.
* (iv) `U` has dimension `2`, `P` is a parallelogram with affine coordinates `X, Y` that carry it
  onto `[0,1]²`, and `U` consists of the tuples `(σ a_l ξ + τ b_l η)_l` with real `σ, τ`, where
  `ξ, η` are the linear parts of `X, Y`, and `a` and `b` are lists of nonnegative weights, each
  with sum one. -/
def FourCases (P : MarkedConvexPolygon) {k : ℕ} (U : Submodule ℝ (Fin k → Plane)) : Prop :=
  Module.finrank ℝ U = 0 ∨
  (Module.finrank ℝ U = 1 ∧ ∃ u : Fin k → Plane, U = Submodule.span ℝ {u} ∧
    (∃ p ∈ P.carrier, ∀ l, u l ≠ 0 → p ∈ maxFace P (u l)) ∧
    (∃ p ∈ P.carrier, ∀ l, u l ≠ 0 → p ∈ maxFace P (-u l))) ∨
  (Module.finrank ℝ U = 2 ∧ ∃ w : Fin k → ℝ, (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 ∧
    ∀ u : Fin k → Plane, u ∈ U ↔ ∃ v : Plane, ∀ l, u l = w l • v) ∨
  (Module.finrank ℝ U = 2 ∧ ∃ X Y : Plane →ᵃ[ℝ] ℝ, SquareCoordinates P X Y ∧
    ∃ a b : Fin k → ℝ, (∀ l, 0 ≤ a l) ∧ (∀ l, 0 ≤ b l) ∧ ∑ l, a l = 1 ∧ ∑ l, b l = 1 ∧
      ∀ u : Fin k → Plane, u ∈ U ↔
        ∃ σ τ : ℝ, ∀ l, u l = (σ * a l) • linearPart X + (τ * b l) • linearPart Y)

/-! ## 3. Triangulated disks and their drawings -/

/-- The underlying space `|K|` of a finite simplicial complex `K` with vertex set `V`, in
barycentric coordinates: the families of nonnegative reals on `V` with sum one whose nonzero
coordinates all belong to one face of `K`. It carries the subspace topology of `V → ℝ`. -/
def underlyingSpace {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  {t | (∀ v, 0 ≤ t v) ∧ ∑ v, t v = 1 ∧ ∃ f ∈ K.faces, ∀ v, v ∉ f → t v = 0}

/-- A triangulation `T` with prescribed boundary `P`: a finite simplicial complex whose underlying
space is homeomorphic to a closed disk, and whose boundary cycle has exactly the vertices
`b_0, …, b_(m-1)`, in this order, one for each boundary point of `P`.

The vertex set is `Fin P.m ⊕ Fin n`. The vertex `Sum.inl q` is the boundary vertex `b_q`, which
belongs to the point `P.p q`, and the `n` vertices `Sum.inr i` are the interior vertices. This only
gives names to the vertices: every such finite complex is isomorphic to one of this form. -/
structure TriangulatedDisk (P : MarkedConvexPolygon) where
  /-- The number of interior vertices. -/
  n : ℕ
  /-- The simplicial complex. Every element of its vertex set is a vertex. -/
  complex : AbstractSimplicialComplex (Fin P.m ⊕ Fin n)
  /-- Consecutive boundary vertices are joined by an edge. -/
  boundary_edge : ∀ q : Fin P.m, {Sum.inl q, Sum.inl (P.next q)} ∈ complex.faces
  /-- The underlying space is homeomorphic to the closed unit disk, and the points that go to the
  unit circle are exactly those of the edges between consecutive boundary vertices. -/
  isDisk : ∃ h : ↥(underlyingSpace complex) ≃ₜ ↥(Metric.closedBall (0 : Plane) 1),
    ∀ t, ‖(h t : Plane)‖ = 1 ↔
      ∃ q : Fin P.m, ∀ v, v ≠ Sum.inl q → v ≠ Sum.inl (P.next q) → t.val v = 0

/-- `T` has no dividing edge: two boundary vertices joined by an edge are consecutive on the
boundary cycle. -/
def NoDividingEdge {P : MarkedConvexPolygon} (T : TriangulatedDisk P) : Prop :=
  ∀ q r : Fin P.m, q ≠ r → {Sum.inl q, Sum.inl r} ∈ T.complex.faces →
    r = P.next q ∨ q = P.next r

/-- The position of each vertex: `P.p q` for the boundary vertex `b_q`, and `x i` for the interior
vertex `i`. -/
def vertexPosition {P : MarkedConvexPolygon} (T : TriangulatedDisk P) (x : Fin T.n → Plane) :
    Fin P.m ⊕ Fin T.n → Plane :=
  Sum.elim P.p x

/-- The map `φ_x : |T| → ℝ²` that is affine on every simplex and sends each vertex to its
position. -/
def drawingMap {P : MarkedConvexPolygon} (T : TriangulatedDisk P) (x : Fin T.n → Plane)
    (t : ↥(underlyingSpace T.complex)) : Plane :=
  ∑ v, t.val v • vertexPosition T x v

/-- The drawing space `GT(P,T)`: the positions `x` of the interior vertices, all in the interior of
`P`, for which `φ_x` is a homeomorphism of `|T|` onto `P`. As a type it has the topology induced
from `(ℝ²)^n`. -/
def drawingSpace {P : MarkedConvexPolygon} (T : TriangulatedDisk P) : Set (Fin T.n → Plane) :=
  {x | (∀ i, x i ∈ interior P.carrier) ∧
    ∃ h : ↥(underlyingSpace T.complex) ≃ₜ ↥P.carrier, ∀ t, (h t : Plane) = drawingMap T x t}

/-- An admissible pair `(T, v)`: a triangulation `T` with prescribed boundary `P` and no dividing
edge, and `k` distinct interior vertices `v_1, …, v_k` in a chosen order. So `T` has at least `k`
interior vertices. -/
structure AdmissiblePair (P : MarkedConvexPolygon) (k : ℕ) where
  /-- The triangulation. -/
  T : TriangulatedDisk P
  /-- It has no dividing edge. -/
  noDividingEdge : NoDividingEdge T
  /-- The distinguished interior vertices. -/
  v : Fin k → Fin T.n
  /-- They are distinct. -/
  v_injective : Function.Injective v

/-- The map `E : GT(P,T) → ℝ^s`, `E(x) = L(x_{v_1}, …, x_{v_k})`. -/
def constraintMap {P : MarkedConvexPolygon} {k s : ℕ} (A : AdmissiblePair P k)
    (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) (x : ↥(drawingSpace A.T)) : Fin s → ℝ :=
  L fun l => x.val (A.v l)

/-- The set `B = L((int P)^k)`. -/
def constraintBase (P : MarkedConvexPolygon) {k s : ℕ}
    (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) : Set (Fin s → ℝ) :=
  L '' {z | ∀ l, z l ∈ interior P.carrier}

/-! ## 4. Fibrations and deformation retractions -/

/-- `p` maps `X` onto the subset `B` of `Z` and, as a map to the subspace `B`, is a Hurewicz
fibration: it is continuous, and for every topological space `Y` (in any fixed universe `u₃`),
every homotopy `F : Y × [0,1] → B` and every continuous lift `g` of its start, there is a homotopy
`G` that lifts `F` and starts at `g`. -/
def IsHurewiczFibrationOnto.{u₁, u₂, u₃} {X : Type u₁} {Z : Type u₂} [TopologicalSpace X]
    [TopologicalSpace Z] (p : X → Z) (B : Set Z) : Prop :=
  Continuous p ∧ Set.range p = B ∧
    ∀ (Y : Type u₃) [TopologicalSpace Y] (F : Y × unitInterval → Z) (g : Y → X),
      Continuous F → (∀ y, F y ∈ B) → Continuous g → (∀ y, p (g y) = F (y, 0)) →
        ∃ G : Y × unitInterval → X, Continuous G ∧ (∀ y, G (y, 0) = g y) ∧ ∀ y, p (G y) = F y

/-- `H` is a strong deformation retraction of the space `X` onto its subset `D`: a homotopy from
the identity to a map with values in `D` that fixes every point of `D` at all times. -/
def IsStrongDeformationRetraction.{u} {X : Type u} [TopologicalSpace X] (D : Set X)
    (H : X × unitInterval → X) : Prop :=
  Continuous H ∧ (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) ∈ D) ∧ ∀ x ∈ D, ∀ t, H (x, t) = x

/-! ## 5. The winding function -/

/-- The unit vector `(cos θ, sin θ)`. -/
def unitVector (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- The signed angle from `a` to `b`, counterclockwise positive: the argument in `(-π, π]` of the
complex number with real part `⟨a, b⟩` and imaginary part `det (a, b)`. For nonzero vectors that
are not opposite it lies in `(-π, π)`. -/
def signedAngle (a b : Plane) : ℝ :=
  Complex.arg ⟨a 0 * b 0 + a 1 * b 1, a 0 * b 1 - a 1 * b 0⟩

/-- For a vector `w` with `⟨(cos θ, sin θ), w⟩ > 0`, the argument of `w` that lies in
`(θ - π/2, θ + π/2)`. -/
def argumentNear (θ : ℝ) (w : Plane) : ℝ :=
  θ + signedAngle (unitVector θ) w

/-- `(cos β, sin β)` is the outward unit normal of a side of `P` that contains the boundary point
`P.p b`: its maximal face contains `P.p b` and is more than one point. -/
def IsSideNormalAt (P : MarkedConvexPolygon) (b : Fin P.m) (β : ℝ) : Prop :=
  P.p b ∈ maxFace P (unitVector β) ∧ (maxFace P (unitVector β)).Nontrivial

/-- The set `𝒢` of the drawings `x` with `⟨ν, x_{v_i} - x_{v_j}⟩ > 0`. -/
def directedDrawings {P : MarkedConvexPolygon} {k : ℕ} (A : AdmissiblePair P k) (i j : Fin k)
    (ν : Plane) : Set ↥(drawingSpace A.T) :=
  {x | 0 < inner ℝ ν (x.val (A.v i) - x.val (A.v j))}

/-- A guide path for the distinguished vertices `v_i` and `v_j`: vertices `g_0, …, g_M` of `T` with
`M ≥ 1`, consecutive ones joined by edges, from a boundary vertex `g_0` to `g_M = v_i`, none of
them equal to `v_j`. Vertices may repeat. -/
structure GuidePath {P : MarkedConvexPolygon} {k : ℕ} (A : AdmissiblePair P k) (i j : Fin k) where
  /-- The number of steps. -/
  M : ℕ
  /-- There is at least one step. -/
  one_le : 1 ≤ M
  /-- The vertices of the path. -/
  g : Fin (M + 1) → Fin P.m ⊕ Fin A.T.n
  /-- Consecutive vertices are distinct. -/
  step_ne : ∀ q : Fin M, g q.castSucc ≠ g q.succ
  /-- Consecutive vertices are joined by an edge. -/
  step_edge : ∀ q : Fin M, {g q.castSucc, g q.succ} ∈ A.T.complex.faces
  /-- The index of the boundary vertex where the path starts. -/
  start : Fin P.m
  /-- The path starts there. -/
  g_zero : g 0 = Sum.inl start
  /-- The path ends at `v_i`. -/
  g_last : g (Fin.last M) = Sum.inr (A.v i)
  /-- The path avoids `v_j`. -/
  avoids : ∀ q, g q ≠ Sum.inr (A.v j)

/-- The total turn `τ_g(x)`: the sum over the steps of the guide path of the signed angle, seen
from the drawn position of `v_j`, from one drawn vertex of the path to the next. -/
def totalTurn {P : MarkedConvexPolygon} {k : ℕ} {A : AdmissiblePair P k} {i j : Fin k}
    (γ : GuidePath A i j) (x : ↥(drawingSpace A.T)) : ℝ :=
  ∑ q : Fin γ.M, signedAngle
    (vertexPosition A.T x.val (γ.g q.castSucc) - x.val (A.v j))
    (vertexPosition A.T x.val (γ.g q.succ) - x.val (A.v j))

/-- The winding function `J_g(x) = (τ_g(x) - α(x) + β_{g_0}(x)) / (2π)`. Here `α(x)` is an
argument of `x_{v_i} - x_{v_j}`. It lies in `(α₀ - π/2, α₀ + π/2)` when `x` is in the set `𝒢` for
`ν = (cos α₀, sin α₀)`. The term `β_{g_0}(x)` is an argument of `p - x_{v_j}`, where `p` is the
position of the boundary vertex `g_0` at which the path starts. It lies in
`(β g_0 - π/2, β g_0 + π/2)` when `β` assigns to each boundary vertex the angle of the outward unit
normal of a side that contains its position. -/
def windingFunction {P : MarkedConvexPolygon} {k : ℕ} {A : AdmissiblePair P k} {i j : Fin k}
    (γ : GuidePath A i j) (α₀ : ℝ) (β : Fin P.m → ℝ) (x : ↥(drawingSpace A.T)) : ℝ :=
  (totalTurn γ x - argumentNear α₀ (x.val (A.v i) - x.val (A.v j)) +
    argumentNear (β γ.start) (P.p γ.start - x.val (A.v j))) / (2 * Real.pi)

/-! ## 6. The theorem -/

/-- **Linear constraints with connected fibres.** Let `P` be a compact convex polygon with marked
boundary, `k, s ≥ 1`, and `L : (ℝ²)^k → ℝ^s` a linear map with row space `U`. For an admissible
pair `(T, v)` let `E(x) = L(x_{v_1}, …, x_{v_k})` on the drawing space `GT(P,T)`, and let
`B = L((int P)^k)`. The theorem has five parts.

1. Four conditions are equivalent: (a) for every admissible pair and every convex `C ⊆ ℝ^s` the
   preimage `E⁻¹(C)` is empty or contractible; (b) for every admissible pair every fibre of `E` is
   empty or connected; (c) `CommonMaxFaces P U`; (d) `FourCases P U`.
2. If (c) holds, then for every admissible pair there is a continuous retargeting map
   `R : GT(P,T) × B → GT(P,T)` with `E(R(x,z)) = z` and `R(x,E(x)) = x`. Moreover `E` is a Hurewicz
   fibration onto `B` and has a continuous section `σ`, there is a strong deformation retraction
   of `GT(P,T)` onto `σ(B)` that preserves `E`, and for every subset `S` of `B` the preimage
   `E⁻¹(S)` strongly deformation retracts onto `σ(S)`.
3. If (c) fails, there are indices `i ≠ j`, a unit vector `ν` and a nonempty relatively open subset
   `W` of the image of `L`, which depend only on `P` and `L`, such that `⟨ν, x_{v_i} - x_{v_j}⟩ > 0`
   for every drawing `x` of every admissible pair with `E(x) ∈ W`. For these, for every angle `α₀`
   of `ν` and every choice `β` of side normals (one exists), every admissible pair has a guide
   path, and the position of `v_j` is on no drawn segment of a guide path. On
   `𝒢 = {x | ⟨ν, x_{v_i} - x_{v_j}⟩ > 0}` each winding function is continuous, has integer values,
   and takes at most `n` values, where `n` is the number of interior vertices of `T`, and the
   winding functions of two guide paths differ by a constant. For every `N ≥ 1` there is one
   admissible pair with
   `n ≤ 16 N + 4 + 4 k + m (m - 3) / 2` such that for every `c ∈ W` each winding function takes at
   least `N` values on the fibre `E⁻¹(c)`, and this fibre has at least `N` connected components.
   Moreover `W = L(O)` for one nonempty open set `O` of tuples in `(int P)^k` with the following
   property. For all `N ≥ 1` and `n ≥ k + 4 N - 3` there is an admissible pair with exactly `n`
   interior vertices such that every `y ∈ O` has `N` drawings `x` with `x_{v_l} = y_l` for all `l`,
   at which each winding function takes `N` different values. For every `c ∈ W` each winding
   function then takes at least `N` values on `E⁻¹(c)`, and this fibre has at least `N` connected
   components.
4. Condition (c) holds for `L` and every polygon exactly when `L` is a linear map composed with a
   weighted centre `z ↦ ∑ l, w_l z_l`, for nonnegative weights with sum one.
5. If `X, Y` are affine coordinates that carry `P` onto `[0,1]²`, then for every triangulation `T`
   with prescribed boundary `P` and no dividing edge, and any two distinct interior vertices `v`
   and `w`, the map `x ↦ (X(x_v), Y(x_w))` is a Hurewicz fibration of `GT(P,T)` onto `(0,1)²` with
   contractible fibres.

The universe `u` is that of the spaces against which the homotopy lifting property is stated. -/
theorem linear_constraints_connected_fibres.{u} (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (P : MarkedConvexPolygon) (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) :
    -- Part 1: the four equivalent conditions.
    List.TFAE [
      ∀ (A : AdmissiblePair P k) (C : Set (Fin s → ℝ)), Convex ℝ C →
        constraintMap A L ⁻¹' C = ∅ ∨ ContractibleSpace ↥(constraintMap A L ⁻¹' C),
      ∀ (A : AdmissiblePair P k) (c : Fin s → ℝ),
        constraintMap A L ⁻¹' {c} = ∅ ∨ IsConnected (constraintMap A L ⁻¹' {c}),
      CommonMaxFaces P (rowSpace L),
      FourCases P (rowSpace L)] ∧
    -- Part 2: retargeting, fibration, section and retractions when they hold.
    (CommonMaxFaces P (rowSpace L) → ∀ A : AdmissiblePair P k,
      (∃ R : ↥(drawingSpace A.T) × ↥(constraintBase P L) → ↥(drawingSpace A.T),
        Continuous R ∧ (∀ x z, constraintMap A L (R (x, z)) = z.val) ∧
          ∀ x z, z.val = constraintMap A L x → R (x, z) = x) ∧
      IsHurewiczFibrationOnto.{0, 0, u} (constraintMap A L) (constraintBase P L) ∧
      ∃ σ : ↥(constraintBase P L) → ↥(drawingSpace A.T),
        Continuous σ ∧ (∀ z, constraintMap A L (σ z) = z.val) ∧
        (∃ H : ↥(drawingSpace A.T) × unitInterval → ↥(drawingSpace A.T),
          IsStrongDeformationRetraction (Set.range σ) H ∧
            ∀ x t, constraintMap A L (H (x, t)) = constraintMap A L x) ∧
        ∀ S : Set ↥(constraintBase P L),
          ∃ H : ↥(constraintMap A L ⁻¹' (Subtype.val '' S)) × unitInterval →
              ↥(constraintMap A L ⁻¹' (Subtype.val '' S)),
            IsStrongDeformationRetraction {x | x.val ∈ σ '' S} H) ∧
    -- Part 3: separation and winding when they fail.
    (¬ CommonMaxFaces P (rowSpace L) →
      ∃ (i j : Fin k) (ν : Plane) (W : Set (Fin s → ℝ)),
        i ≠ j ∧ ‖ν‖ = 1 ∧ W.Nonempty ∧
        (∃ O : Set (Fin s → ℝ), IsOpen O ∧ W = O ∩ Set.range L) ∧
        (∀ (A : AdmissiblePair P k) (x : ↥(drawingSpace A.T)),
          constraintMap A L x ∈ W → 0 < inner ℝ ν (x.val (A.v i) - x.val (A.v j))) ∧
        (∃ β : Fin P.m → ℝ, ∀ b, IsSideNormalAt P b (β b)) ∧
        (∀ A : AdmissiblePair P k, Nonempty (GuidePath A i j)) ∧
        (∀ (A : AdmissiblePair P k) (γ : GuidePath A i j) (x : ↥(drawingSpace A.T))
          (q : Fin γ.M), x.val (A.v j) ∉ segment ℝ (vertexPosition A.T x.val (γ.g q.castSucc))
            (vertexPosition A.T x.val (γ.g q.succ))) ∧
        (∀ (α₀ : ℝ) (β : Fin P.m → ℝ), unitVector α₀ = ν → (∀ b, IsSideNormalAt P b (β b)) →
          ∀ A : AdmissiblePair P k,
            (∀ γ : GuidePath A i j,
              ContinuousOn (windingFunction γ α₀ β) (directedDrawings A i j ν) ∧
              (∀ x ∈ directedDrawings A i j ν, ∃ z : ℤ, windingFunction γ α₀ β x = z) ∧
              (windingFunction γ α₀ β '' directedDrawings A i j ν).encard ≤ A.T.n) ∧
            ∀ γ γ' : GuidePath A i j, ∃ d : ℝ, ∀ x ∈ directedDrawings A i j ν,
              windingFunction γ α₀ β x - windingFunction γ' α₀ β x = d) ∧
        (∀ N : ℕ, 1 ≤ N → ∃ A : AdmissiblePair P k,
          (A.T.n : ℝ) ≤ 16 * N + (4 + 4 * k + (P.m : ℝ) * ((P.m : ℝ) - 3) / 2) ∧
          ∀ c ∈ W,
            (∀ (α₀ : ℝ) (β : Fin P.m → ℝ), unitVector α₀ = ν →
              (∀ b, IsSideNormalAt P b (β b)) → ∀ γ : GuidePath A i j,
                (N : ℕ∞) ≤ (windingFunction γ α₀ β '' (constraintMap A L ⁻¹' {c})).encard) ∧
            (N : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(constraintMap A L ⁻¹' {c}))) ∧
        ∃ O : Set (Fin k → Plane), IsOpen O ∧ O.Nonempty ∧
          (∀ y ∈ O, ∀ l, y l ∈ interior P.carrier) ∧ W = L '' O ∧
          ∀ N n : ℕ, 1 ≤ N → k + 4 * N ≤ n + 3 → ∃ A : AdmissiblePair P k, A.T.n = n ∧
            (∀ y ∈ O, ∃ X : Fin N → ↥(drawingSpace A.T), (∀ a l, (X a).val (A.v l) = y l) ∧
              ∀ (α₀ : ℝ) (β : Fin P.m → ℝ), unitVector α₀ = ν →
                (∀ b, IsSideNormalAt P b (β b)) → ∀ γ : GuidePath A i j,
                  Function.Injective fun a => windingFunction γ α₀ β (X a)) ∧
            ∀ c ∈ W,
              (∀ (α₀ : ℝ) (β : Fin P.m → ℝ), unitVector α₀ = ν →
                (∀ b, IsSideNormalAt P b (β b)) → ∀ γ : GuidePath A i j,
                  (N : ℕ∞) ≤ (windingFunction γ α₀ β '' (constraintMap A L ⁻¹' {c})).encard) ∧
              (N : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(constraintMap A L ⁻¹' {c}))) ∧
    -- Part 4: the linear maps that work for every polygon.
    ((∀ Q : MarkedConvexPolygon, CommonMaxFaces Q (rowSpace L)) ↔
      ∃ (A : Plane →ₗ[ℝ] (Fin s → ℝ)) (w : Fin k → ℝ),
        (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 ∧ ∀ z : Fin k → Plane, L z = A (∑ l, w l • z l)) ∧
    -- Part 5: one coordinate of each of two vertices, on a parallelogram.
    (∀ X Y : Plane →ᵃ[ℝ] ℝ, SquareCoordinates P X Y →
      ∀ T : TriangulatedDisk P, NoDividingEdge T → ∀ v w : Fin T.n, v ≠ w →
        IsHurewiczFibrationOnto.{0, 0, u}
          (fun x : ↥(drawingSpace T) => (X (x.val v), Y (x.val w)))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∧
        ∀ c ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
          ContractibleSpace
            ↥((fun x : ↥(drawingSpace T) => (X (x.val v), Y (x.val w))) ⁻¹' {c})) := by
  sorry

end LinearConstraintsConnectedFibresAllDrawings
