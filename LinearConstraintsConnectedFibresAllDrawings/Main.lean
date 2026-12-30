/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.AllPolygons
public import LinearConstraintsConnectedFibresAllDrawings.Fibres
public import LinearConstraintsConnectedFibresAllDrawings.Twist
public import LinearConstraintsConnectedFibresAllDrawings.Winding

/-!
# The main theorem

The five parts are put together from the other files.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology
open scoped Real

variable {P : MarkedConvexPolygon} {k s : ℕ}

/-- The image of an open set under a linear map is relatively open in the image of the map. -/
theorem exists_open_image (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) {O : Set (Fin k → Plane)}
    (hO : IsOpen O) : ∃ O' : Set (Fin s → ℝ), IsOpen O' ∧ L '' O = O' ∩ range L := by
  have h : IsOpenMap L.rangeRestrict :=
    L.rangeRestrict.isOpenMap_of_finiteDimensional L.surjective_rangeRestrict
  obtain ⟨O', hO', he⟩ := isOpen_induced_iff.1 (h O hO)
  refine ⟨O', hO', ?_⟩
  ext c
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, y, rfl⟩
    have : L.rangeRestrict y ∈ Subtype.val ⁻¹' O' := he ▸ ⟨y, hy, rfl⟩
    exact this
  · rintro ⟨hc, y, rfl⟩
    have : L.rangeRestrict y ∈ L.rangeRestrict '' O := by rw [← he]; exact hc
    obtain ⟨y', hy', h'⟩ := this
    exact ⟨y', hy', congrArg Subtype.val h'⟩

/-- If a continuous function that has only integer values takes `N` different values, then its
domain has at least `N` connected components. -/
theorem le_components {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} (hf : Continuous f)
    (hz : ∀ x, ∃ z : ℤ, f x = z) {N : ℕ} {X : Fin N → Z}
    (hX : Function.Injective fun a => f (X a)) : (N : ℕ∞) ≤ ENat.card (ConnectedComponents Z) := by
  have : Function.Injective fun a => (X a : ConnectedComponents Z) := by
    intro a b hab
    have h : X a ∈ connectedComponent (X b) := by
      rw [← ConnectedComponents.coe_eq_coe.1 hab]; exact mem_connectedComponent
    exact hX (const_of_int isPreconnected_connectedComponent hf.continuousOn (fun x _ => hz x) h
      mem_connectedComponent)
  have h := ENat.card_le_card_of_injective this
  simpa using h

/-- Larger total turns mean larger values of the winding function here, because the angles at both
ends of the guide path depend on the prescribed positions only. By `winding_sub` one guide path is
enough. -/
theorem winding_injective {A : AdmissiblePair P k} {i j : Fin k} (γ₀ : GuidePath A i j) {N : ℕ}
    {y : Fin k → Plane} {X : ℕ → ↥(drawingSpace A.T)}
    (hX : ∀ a < N, (∀ l, (X a).val (A.v l) = y l) ∧
      (a + 1 < N → totalTurn γ₀ (X a) < totalTurn γ₀ (X (a + 1)))) (α₀ : ℝ) {β : Fin P.m → ℝ}
    (hβ : ∀ b, IsSideNormalAt P b (β b)) (γ : GuidePath A i j) :
    Function.Injective fun a : Fin N => windingFunction γ α₀ β (X a) := by
  obtain ⟨d, hd⟩ := winding_sub γ γ₀ α₀ hβ
  have mono : ∀ a b : ℕ, a < b → b < N → totalTurn γ₀ (X a) < totalTurn γ₀ (X b) := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      intro hb
      have h1 := (hX b (by omega)).2 hb
      rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
      · exact (ih h (by omega)).trans h1
      · exact h1
  have lt : ∀ a b : Fin N, a < b →
      windingFunction γ α₀ β (X a) < windingFunction γ α₀ β (X b) := by
    intro a b hab
    have h1 := hd (X a)
    have h2 := hd (X b)
    have h3 : windingFunction γ₀ α₀ β (X a) < windingFunction γ₀ α₀ β (X b) := by
      simp only [windingFunction, (hX a a.2).1, (hX b b.2).1]
      have := mono a b hab b.2
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (lt a b h).ne
  · exact h
  · exact absurd hab (lt b a h).ne'

/-- The choices of Part 3 that depend only on `P` and `L`, and the `N` drawings over each tuple in
`O`. This joins Sections 5 and 8 of the written proof. -/
theorem exists_failure (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ))
    (h : ¬ CommonMaxFaces P (rowSpace L)) :
    ∃ (i j : Fin k) (ν : Plane) (O : Set (Fin k → Plane)),
      i ≠ j ∧ ‖ν‖ = 1 ∧ IsOpen O ∧ O.Nonempty ∧ (∀ y ∈ O, ∀ l, y l ∈ interior P.carrier) ∧
      (∀ (A : AdmissiblePair P k) (x : ↥(drawingSpace A.T)),
        constraintMap A L x ∈ L '' O → 0 < inner ℝ ν (x.val (A.v i) - x.val (A.v j))) ∧
      ∀ N n : ℕ, 1 ≤ N → k + 4 * N ≤ n + 3 → ∃ A : AdmissiblePair P k, A.T.n = n ∧
        ∀ y ∈ O, ∃ X : Fin N → ↥(drawingSpace A.T), (∀ a l, (X a).val (A.v l) = y l) ∧
          ∀ (α₀ : ℝ) (β : Fin P.m → ℝ), (∀ b, IsSideNormalAt P b (β b)) →
            ∀ γ : GuidePath A i j, Function.Injective fun a => windingFunction γ α₀ β (X a) := by
  obtain ⟨u, hu, i, j, hdis⟩ := exists_disjoint_faces h
  obtain ⟨ν, ε, hν, hε, hcap⟩ := exists_caps hdis
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨p, hp⟩ := maxFace_nonempty P (u i)
    exact hdis ⟨p, hp, hp⟩
  obtain ⟨O, hO, hOn, hOd, hOt⟩ := exists_twisted (P := P) u hij hε
  obtain ⟨g, -, hg⟩ := exists_functional L hu
  refine ⟨i, j, ν, O, hij, hν, hO, hOn, fun y hy => (hOd y hy).1, fun A x hx => ?_,
    fun N n hN hn => ?_⟩
  · obtain ⟨y, hy, he⟩ := hx
    have h1 : deficit P u (fun l => x.val (A.v l)) < ε := by
      rw [deficit_eq u _ y (by rw [hg, hg, he]; rfl)]
      exact (hOd y hy).2
    have hin : ∀ l, x.val (A.v l) ∈ P.carrier := fun l => interior_subset (x.2.1 _)
    exact hcap _ (maxFace_nonempty P (u i)).choose_spec _ (maxFace_nonempty P (u j)).choose_spec _
      (hin i) _ (hin j) ((le_deficit u (z := fun l => x.val (A.v l)) hin i).trans_lt h1)
      ((le_deficit u (z := fun l => x.val (A.v l)) hin j).trans_lt h1)
  · obtain ⟨A, hAn, γ₀, hA⟩ := hOt N n hN hn
    refine ⟨A, hAn, fun y hy => ?_⟩
    obtain ⟨X, hX⟩ := hA y hy
    exact ⟨fun a => X a, fun a => (hX a a.2).1, fun α₀ β hβ γ => winding_injective γ₀ hX α₀ hβ γ⟩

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
  have _ := hs
  have part3 := exists_failure (P := P) L
  have fail2 : (∀ (A : AdmissiblePair P k) (c : Fin s → ℝ),
      constraintMap A L ⁻¹' {c} = ∅ ∨ IsConnected (constraintMap A L ⁻¹' {c})) →
      CommonMaxFaces P (rowSpace L) := by
    intro hb
    by_contra hc
    obtain ⟨i, j, ν, O, hij, hν, -, ⟨y, hy⟩, -, hdir, hN⟩ := part3 hc
    obtain ⟨A, -, hA⟩ := hN 2 (k + 5) (by norm_num) (by omega)
    obtain ⟨X, hXy, hJ⟩ := hA y hy
    let c := L y
    have hcW : c ∈ L '' O := ⟨y, hy, rfl⟩
    have hX : ∀ a, constraintMap A L (X a) = c := fun a => congrArg L (funext (hXy a))
    obtain ⟨β, hβ⟩ := exists_sideNormals P
    obtain ⟨α₀, t, ht, hα₀⟩ := exists_unitVector (v := ν) (by rintro rfl; simp at hν)
    obtain ⟨γ, -⟩ := exists_guide A hij
    have hsub : constraintMap A L ⁻¹' {c} ⊆ directedDrawings A i j (unitVector α₀) := by
      intro x hx
      have := hdir A x (by rw [show constraintMap A L x = c from hx]; exact hcW)
      change 0 < inner ℝ (unitVector α₀) _
      rw [hα₀, real_inner_smul_left]; exact mul_pos ht this
    have hconn := (hb A c).resolve_left fun h => by
      have : X 0 ∈ constraintMap A L ⁻¹' {c} := hX 0
      rw [h] at this; exact this
    have := const_of_int hconn.isPreconnected ((winding_continuousOn γ hβ).mono hsub)
      (fun x _ => winding_int hij γ α₀ β x) (hX 0) (hX 1)
    exact absurd (hJ α₀ β hβ γ this) (by decide)
  refine ⟨?_, fun hc A => ?_, fun hc => ?_, ?_, fun X Y hXY T hN v w _ => ?_⟩
  · -- Part 1
    tfae_have 1 → 2 := by
      intro h A c
      rcases h A {c} (convex_singleton c) with h | h
      · exact Or.inl h
      · exact Or.inr (isConnected_iff_connectedSpace.2 inferInstance)
    tfae_have 2 → 3 := fail2
    tfae_have 3 ↔ 4 := commonMaxFaces_iff
    tfae_have 4 → 1 := by
      intro h A C hC
      obtain ⟨r⟩ := exists_retargeting hk h A
      exact r.contractible (convex_constraintBase P L) hC
    tfae_finish
  · -- Part 2
    obtain ⟨r⟩ := exists_retargeting hk (commonMaxFaces_iff.1 hc) A
    exact ⟨⟨r.R, r.contR, r.E_R, r.R_E⟩, r.fibration, r.sec, r.continuous_sec, r.E_sec,
      ⟨r.defo, r.isSDR, r.E_defo⟩, r.exists_SDR_preimage⟩
  · -- Part 3
    obtain ⟨i, j, ν, O, hij, hν, hO, hOn, hOi, hdir, hN⟩ := part3 hc
    -- the values and the components over one point of `W`
    have fibres : ∀ (N : ℕ) (A : AdmissiblePair P k),
        (∀ y ∈ O, ∃ X : Fin N → ↥(drawingSpace A.T), (∀ a l, (X a).val (A.v l) = y l) ∧
          ∀ (α₀ : ℝ) (β : Fin P.m → ℝ), (∀ b, IsSideNormalAt P b (β b)) →
            ∀ γ : GuidePath A i j, Function.Injective fun a => windingFunction γ α₀ β (X a)) →
        ∀ c ∈ L '' O,
          (∀ (α₀ : ℝ) (β : Fin P.m → ℝ), unitVector α₀ = ν →
            (∀ b, IsSideNormalAt P b (β b)) → ∀ γ : GuidePath A i j,
              (N : ℕ∞) ≤ (windingFunction γ α₀ β '' (constraintMap A L ⁻¹' {c})).encard) ∧
          (N : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(constraintMap A L ⁻¹' {c})) := by
      rintro N A hA c ⟨y, hy, rfl⟩
      have hcW : L y ∈ L '' O := ⟨y, hy, rfl⟩
      obtain ⟨X, hXy, hJ⟩ := hA y hy
      have hX : ∀ a, constraintMap A L (X a) = L y := fun a => congrArg L (funext (hXy a))
      constructor
      · rintro α₀ β - hβ γ
        have h2 : range (fun a => windingFunction γ α₀ β (X a)) ⊆
            windingFunction γ α₀ β '' (constraintMap A L ⁻¹' {L y}) := by
          rintro _ ⟨a, rfl⟩; exact ⟨X a, hX a, rfl⟩
        refine le_trans (le_of_eq ?_) (Set.encard_le_encard h2)
        rw [← Set.image_univ, (hJ α₀ β hβ γ).encard_image, Set.encard_univ,
          ENat.card_eq_coe_fintype_card,
          Fintype.card_fin]
      · obtain ⟨β, hβ⟩ := exists_sideNormals P
        obtain ⟨α₀, t, ht, hα₀⟩ := exists_unitVector (v := ν) (by rintro rfl; simp at hν)
        obtain ⟨γ, -⟩ := exists_guide A hij
        have hsub : constraintMap A L ⁻¹' {L y} ⊆ directedDrawings A i j (unitVector α₀) := by
          intro x hx
          have := hdir A x (by rw [show constraintMap A L x = L y from hx]; exact hcW)
          change 0 < inner ℝ (unitVector α₀) _
          rw [hα₀, real_inner_smul_left]; exact mul_pos ht this
        exact le_components (f := fun x : ↥(constraintMap A L ⁻¹' {L y}) =>
            windingFunction γ α₀ β x.val)
          (continuousOn_iff_continuous_domRestrict.1 ((winding_continuousOn γ hβ).mono hsub))
          (fun x => winding_int hij γ α₀ β x.val) (X := fun a => ⟨X a, hX a⟩) (hJ α₀ β hβ γ)
    refine ⟨i, j, ν, L '' O, hij, hν, hOn.image _, exists_open_image L hO, hdir,
      exists_sideNormals P, fun A => ?_, fun A γ x q => guide_not_mem γ x q, ?_, fun N h1 => ?_,
      O, hO, hOn, hOi, rfl, fun N n h1 hn => ?_⟩
    · obtain ⟨γ, -⟩ := exists_guide A hij
      exact ⟨γ⟩
    · rintro α₀ β rfl hβ A
      refine ⟨fun γ => ⟨winding_continuousOn γ hβ, fun x _ => winding_int hij γ α₀ β x,
        winding_encard hij γ α₀ hβ⟩, fun γ γ' => ?_⟩
      obtain ⟨d, hd⟩ := winding_sub γ γ' α₀ hβ
      exact ⟨d, fun x _ => hd x⟩
    · obtain ⟨A, hn, hA⟩ := hN N (k + 4 * N - 3) h1 (by omega)
      refine ⟨A, ?_, fibres N A hA⟩
      have h1 : (A.T.n : ℝ) + 3 = k + 4 * N := by
        have : A.T.n + 3 = k + 4 * N := by omega
        exact_mod_cast this
      have h2 : (3 : ℝ) ≤ P.m := by exact_mod_cast P.three_le
      have h3 : 0 ≤ (P.m : ℝ) * ((P.m : ℝ) - 3) / 2 := by
        have : 0 ≤ (P.m : ℝ) - 3 := by linarith
        positivity
      have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h5 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    · obtain ⟨A, hAn, hA⟩ := hN N n h1 hn
      refine ⟨A, hAn, fun y hy => ?_, fibres N A hA⟩
      obtain ⟨X, hXy, hJ⟩ := hA y hy
      exact ⟨X, hXy, fun α₀ β _ hβ γ => hJ α₀ β hβ γ⟩
  · -- Part 4
    constructor
    · exact exists_centre hk
    · rintro ⟨A, w, hw, -, hL⟩ Q
      exact commonMaxFaces_of_centre hw hL Q
  · -- Part 5
    obtain ⟨r⟩ := exists_retargeting_box hXY hN v w
    refine ⟨r.fibration, fun c hc => ?_⟩
    refine (r.contractible ((convex_Ioo _ _).prod (convex_Ioo _ _))
      (convex_singleton c)).resolve_left fun h => ?_
    have : r.sec ⟨c, hc⟩ ∈ (fun x : ↥(drawingSpace T) => (X (x.val v), Y (x.val w))) ⁻¹' {c} :=
      r.E_sec ⟨c, hc⟩
    rw [h] at this; exact this

end LinearConstraintsConnectedFibresAllDrawings
