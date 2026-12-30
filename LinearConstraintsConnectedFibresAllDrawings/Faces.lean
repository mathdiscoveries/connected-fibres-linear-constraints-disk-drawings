/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Retarget

/-!
# The face condition

Maximal faces of linear functionals on the polygon, the normals of its sides, and the square
coordinates of a parallelogram. The file `Classify.lean` uses them to compare conditions (c) and
(d).
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

/-! ### Vectors in the plane -/

/-- The determinant of two vectors. -/
def cr (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

theorem cr_combo {a b : Plane} (h : cr a b ≠ 0) (v : Plane) :
    v = (cr v b / cr a b) • a + (cr a v / cr a b) • b := by
  apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp <;> simp only [cr] <;> ring

theorem eq_zero_of_inner {a b e : Plane} (h : cr a b ≠ 0) (ha : inner ℝ a e = 0)
    (hb : inner ℝ b e = 0) : e = 0 := by
  rw [inner_plane] at ha hb
  have h0 : cr a b * e 0 = 0 := by simp only [cr]; linear_combination b 1 * ha - a 1 * hb
  have h1 : cr a b * e 1 = 0 := by simp only [cr]; linear_combination a 0 * hb - b 0 * ha
  exact plane_ext (by simpa [h] using h0) (by simpa [h] using h1)

theorem parallel_of_inner {n m e : Plane} (hn : n ≠ 0) (he : e ≠ 0) (h1 : inner ℝ n e = 0)
    (h2 : inner ℝ m e = 0) : ∃ c : ℝ, m = c • n := by
  have hz : cr n m = 0 := by
    by_contra h; exact he (eq_zero_of_inner h h1 h2)
  have hp : 0 < n 0 * n 0 + n 1 * n 1 := by
    rw [← inner_plane]; exact real_inner_self_pos.2 hn
  refine ⟨inner ℝ n m / (n 0 * n 0 + n 1 * n 1), ?_⟩
  rw [inner_plane]
  simp only [cr] at hz
  apply plane_ext <;>
    simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hp.ne']
  · linear_combination -n 1 * hz
  · linear_combination n 0 * hz

theorem parallel_of_cr {n m : Plane} (hn : n ≠ 0) (h : cr n m = 0) : ∃ c : ℝ, m = c • n := by
  have hp : 0 < n 0 * n 0 + n 1 * n 1 := by
    rw [← inner_plane]; exact real_inner_self_pos.2 hn
  refine ⟨inner ℝ n m / (n 0 * n 0 + n 1 * n 1), ?_⟩
  rw [inner_plane]
  simp only [cr] at h
  apply plane_ext <;>
    simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hp.ne']
  · linear_combination -n 1 * h
  · linear_combination n 0 * h

/-! ### Maximal faces -/

variable {P : MarkedConvexPolygon}

theorem mem_maxFace {u p : Plane} :
    p ∈ maxFace P u ↔ p ∈ P.carrier ∧ ∀ z ∈ P.carrier, 0 ≤ inner ℝ u (p - z) := by
  simp only [maxFace, Set.mem_ofPred_eq, inner_sub_right, sub_nonneg]

theorem maxFace_nonempty (P : MarkedConvexPolygon) (u : Plane) : (maxFace P u).Nonempty := by
  obtain ⟨o, ho⟩ := P.interior_nonempty
  obtain ⟨p, hp, h⟩ := P.isCompact.exists_isMaxOn ⟨o, interior_subset ho⟩
    (f := fun x => inner ℝ u x) (by fun_prop)
  exact ⟨p, hp, fun z hz => h hz⟩

theorem maxFace_smul {u p : Plane} {c : ℝ} (hc : 0 ≤ c) (h : p ∈ maxFace P u) :
    p ∈ maxFace P (c • u) := by
  rw [mem_maxFace] at h ⊢
  exact ⟨h.1, fun z hz => by rw [real_inner_smul_left]; exact mul_nonneg hc (h.2 z hz)⟩

theorem maxFace_add {u v p : Plane} (h : p ∈ maxFace P u) (h' : p ∈ maxFace P v) :
    p ∈ maxFace P (u + v) := by
  rw [mem_maxFace] at h h' ⊢
  exact ⟨h.1, fun z hz => by rw [inner_add_left]; exact add_nonneg (h.2 z hz) (h'.2 z hz)⟩

theorem maxFace_zero {p : Plane} (h : p ∈ P.carrier) : p ∈ maxFace P 0 := by
  rw [mem_maxFace]; exact ⟨h, fun z _ => by simp⟩

/-- Two points of one maximal face differ by a vector orthogonal to the functional. -/
theorem maxFace_inner {u p q : Plane} (h : p ∈ maxFace P u) (h' : q ∈ maxFace P u) :
    inner ℝ u (p - q) = 0 := by
  rw [inner_sub_right]
  have := h.2 q h'.1
  have := h'.2 p h.1
  linarith

/-- A vector that is constant on the polygon is zero. -/
theorem eq_zero_of_const {u p : Plane} (h : ∀ z ∈ P.carrier, inner ℝ u (p - z) = 0) : u = 0 := by
  by_contra hu
  obtain ⟨i, j, l, hijl⟩ := P.not_collinear
  have e : ∀ q, aff u (inner ℝ u p) (P.p q) = 0 := fun q => by
    have := h _ (P.p_mem q); rw [inner_sub_right] at this; simp only [aff]; linarith
  exact hu (aff_eq_zero_of_three hijl (e i) (e j) (e l)).1

/-- Opposite nonzero vectors have disjoint maximal faces. -/
theorem maxFace_disjoint_neg {u p : Plane} {c : ℝ} (hu : u ≠ 0) (hc : c < 0)
    (h : p ∈ maxFace P u) (h' : p ∈ maxFace P (c • u)) : False := by
  rw [mem_maxFace] at h h'
  refine hu (eq_zero_of_const (P := P) (p := p) fun z hz => ?_)
  have h1 := h.2 z hz
  have h2 := h'.2 z hz
  rw [real_inner_smul_left] at h2
  nlinarith

theorem maxFace_limit {u v p : Plane} (h : ∀ ε : ℝ, 0 < ε → p ∈ maxFace P (u + ε • v)) :
    p ∈ maxFace P u := by
  simp only [mem_maxFace] at h ⊢
  refine ⟨(h 1 one_pos).1, fun z hz => ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hK : 0 < |inner ℝ v (p - z)| + 1 := by positivity
  have := (h (δ / (|inner ℝ v (p - z)| + 1)) (by positivity)).2 z hz
  rw [inner_add_left, real_inner_smul_left] at this
  have h1 : δ / (|inner ℝ v (p - z)| + 1) * inner ℝ v (p - z) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    nlinarith [le_abs_self (inner ℝ v (p - z))]
  linarith

/-- Some vector has a single maximizer. -/
theorem exists_exposing (P : MarkedConvexPolygon) :
    ∃ u p : Plane, p ∈ maxFace P u ∧ ∀ q ∈ maxFace P u, q = p := by
  obtain ⟨o, ho⟩ := P.interior_nonempty
  obtain ⟨p, hp, h⟩ := P.isCompact.exists_isMaxOn ⟨o, interior_subset ho⟩
    (f := fun x => inner ℝ x x) (by fun_prop)
  have h : ∀ z ∈ P.carrier, inner ℝ z z ≤ (inner ℝ p p : ℝ) := fun z hz => h hz
  have e : ∀ z : Plane, (inner ℝ (p - z) (p - z) : ℝ) =
      inner ℝ p p - 2 * inner ℝ p z + inner ℝ z z := fun z => by
    simp only [inner_plane, PiLp.sub_apply]; ring
  have hpp : p ∈ maxFace P p := ⟨hp, fun z hz => by
    have h1 := h z hz
    have h2 : (0 : ℝ) ≤ inner ℝ (p - z) (p - z) := real_inner_self_nonneg
    have := e z
    linarith⟩
  refine ⟨p, p, hpp, fun q hq => ?_⟩
  have h1 := maxFace_inner hpp hq
  rw [inner_sub_right] at h1
  have h2 := e q
  have h3 := h q hq.1
  have h4 : (inner ℝ (p - q) (p - q) : ℝ) = 0 :=
    le_antisymm (by linarith) real_inner_self_nonneg
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h4)).symm

/-! ### Square coordinates from four corners -/

theorem exists_squareCoordinates {ξ η : Plane} (h : cr ξ η ≠ 0) {pp pm mp mm : Plane}
    (h1 : pp ∈ maxFace P ξ ∧ pp ∈ maxFace P η) (h2 : pm ∈ maxFace P ξ ∧ pm ∈ maxFace P (-η))
    (h3 : mp ∈ maxFace P (-ξ) ∧ mp ∈ maxFace P η)
    (h4 : mm ∈ maxFace P (-ξ) ∧ mm ∈ maxFace P (-η)) :
    ∃ X Y : Plane →ᵃ[ℝ] ℝ, SquareCoordinates P X Y ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      linearPart X = α • ξ ∧ linearPart Y = β • η := by
  have hξ : ξ ≠ 0 := by rintro rfl; simp [cr] at h
  have hη : η ≠ 0 := by rintro rfl; simp [cr] at h
  -- a normalized functional
  have key : ∀ (ξ p q : Plane), ξ ≠ 0 → p ∈ maxFace P ξ → q ∈ maxFace P (-ξ) →
      ∃ (X : Plane →ᵃ[ℝ] ℝ) (α : ℝ), 0 < α ∧ linearPart X = α • ξ ∧
        (∀ z, X z = α * inner ℝ ξ (z - q)) ∧ X p = 1 := by
    intro ξ p q hξ hp hq
    have hpos : 0 < inner ℝ ξ (p - q) := by
      refine lt_of_le_of_ne ((mem_maxFace.1 hp).2 q hq.1) fun h0 => ?_
      refine hξ (eq_zero_of_const (P := P) (p := p) fun z hz => ?_)
      have a := (mem_maxFace.1 hp).2 z hz
      have b := (mem_maxFace.1 hq).2 z hz
      rw [inner_neg_left] at b
      rw [inner_sub_right] at *
      linarith
    let α : ℝ := (inner ℝ ξ (p - q))⁻¹
    let X : Plane →ᵃ[ℝ] ℝ :=
      { toFun := fun z => α * inner ℝ ξ (z - q)
        linear := α • (innerₗ Plane ξ)
        map_vadd' := fun z v => by
          simp only [vadd_eq_add, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
            add_sub_assoc, inner_add_right]
          ring }
    refine ⟨X, α, inv_pos.2 hpos, ?_, fun z => rfl, inv_mul_cancel₀ hpos.ne'⟩
    apply plane_ext
    · change α * inner ℝ ξ (EuclideanSpace.single 0 1) = α * ξ 0
      rw [inner_plane]; simp
    · change α * inner ℝ ξ (EuclideanSpace.single 1 1) = α * ξ 1
      rw [inner_plane]; simp
  obtain ⟨X, α, hα, hXl, hX, hX1⟩ := key ξ pp mm hξ h1.1 h4.1
  obtain ⟨Y, β, hβ, hYl, hY, hY1⟩ := key η pp mm hη h1.2 h4.2
  have eX : ∀ {p q}, p ∈ maxFace P ξ → q ∈ maxFace P ξ → X p = X q := fun {p q} hp hq => by
    have := maxFace_inner hp hq
    have e := linearPart_spec X p q
    rw [hXl, real_inner_smul_left, this] at e; linarith
  have eX' : ∀ {p q}, p ∈ maxFace P (-ξ) → q ∈ maxFace P (-ξ) → X p = X q := fun {p q} hp hq => by
    have := maxFace_inner hp hq
    rw [inner_neg_left, neg_eq_zero] at this
    have e := linearPart_spec X p q
    rw [hXl, real_inner_smul_left, this] at e; linarith
  have eY : ∀ {p q}, p ∈ maxFace P η → q ∈ maxFace P η → Y p = Y q := fun {p q} hp hq => by
    have := maxFace_inner hp hq
    have e := linearPart_spec Y p q
    rw [hYl, real_inner_smul_left, this] at e; linarith
  have eY' : ∀ {p q}, p ∈ maxFace P (-η) → q ∈ maxFace P (-η) → Y p = Y q := fun {p q} hp hq => by
    have := maxFace_inner hp hq
    rw [inner_neg_left, neg_eq_zero] at this
    have e := linearPart_spec Y p q
    rw [hYl, real_inner_smul_left, this] at e; linarith
  have hX0 : X mm = 0 := by rw [hX]; simp
  have hY0 : Y mm = 0 := by rw [hY]; simp
  refine ⟨X, Y, ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, ?_⟩, α, β, hα, hβ, hXl, hYl⟩
  · have a1 := (mem_maxFace.1 h1.1).2 z hz
    have a2 := (mem_maxFace.1 h1.2).2 z hz
    have a3 := (mem_maxFace.1 h4.1).2 z hz
    have a4 := (mem_maxFace.1 h4.2).2 z hz
    have b1 := linearPart_spec X pp z
    have b2 := linearPart_spec Y pp z
    have b3 := linearPart_spec X mm z
    have b4 := linearPart_spec Y mm z
    rw [hXl, real_inner_smul_left] at b1 b3
    rw [hYl, real_inner_smul_left] at b2 b4
    rw [inner_neg_left] at a3 a4
    have c1 := mul_nonneg hα.le a1
    have c2 := mul_nonneg hβ.le a2
    have c3 := mul_nonneg hα.le a3
    have c4 := mul_nonneg hβ.le a4
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · simp only [Prod.mk.injEq] at he
    have b1 := linearPart_spec X z z'
    have b2 := linearPart_spec Y z z'
    rw [hXl, real_inner_smul_left, he.1, sub_self] at b1
    rw [hYl, real_inner_smul_left, he.2, sub_self] at b2
    exact sub_eq_zero.1 (eq_zero_of_inner h ((mul_eq_zero.1 b1).resolve_left hα.ne')
      ((mul_eq_zero.1 b2).resolve_left hβ.ne'))
  · rintro ⟨x, y⟩ ⟨⟨x0, x1⟩, y0, y1⟩
    dsimp only at x0 x1 y0 y1
    have hX2 : X pm = 1 := by rw [eX h2.1 h1.1, hX1]
    have hX3 : X mp = 0 := by rw [eX' h3.1 h4.1, hX0]
    have hY2 : Y pm = 0 := by rw [eY' h2.2 h4.2, hY0]
    have hY3 : Y mp = 1 := by rw [eY h3.2 h1.2, hY1]
    have aff2 : ∀ (X : Plane →ᵃ[ℝ] ℝ) (p q : Plane) (s : ℝ),
        X ((1 - s) • p + s • q) = (1 - s) * X p + s * X q := fun X p q s => by
      rw [affine_eq X, affine_eq X p, affine_eq X q, inner_add_right, inner_smul_right,
        inner_smul_right]
      ring
    refine ⟨(1 - y) • ((1 - x) • mm + x • pm) + y • ((1 - x) • mp + x • pp), ?_, ?_⟩
    · exact P.convex (P.convex h4.1.1 h2.1.1 (by linarith) x0 (by ring))
        (P.convex h3.1.1 h1.1.1 (by linarith) x0 (by ring)) (by linarith) y0 (by ring)
    · simp only [aff2, hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3, Prod.mk.injEq]
      constructor <;> ring

/-! ### The normals of the edges -/

/-- The outward normal of the edge that starts at the boundary point `q`. -/
def sideNormal (P : MarkedConvexPolygon) (q : Fin P.m) : Plane :=
  -areaNormal (P.p q) (P.p (P.next q))

theorem sideNormal_ne (q : Fin P.m) : sideNormal P q ≠ 0 :=
  neg_ne_zero.2 (areaNormal_ne (P.p_ne (P.next_ne q).symm))

theorem inner_sideNormal (q : Fin P.m) (z : Plane) :
    inner ℝ (sideNormal P q) (P.p q - z) = signedArea (P.p q) (P.p (P.next q)) z := by
  rw [signedArea_eq_aff, sideNormal, aff, inner_neg_left, inner_sub_right]; ring

theorem inner_sideNormal_next (q : Fin P.m) :
    inner ℝ (sideNormal P q) (P.p q - P.p (P.next q)) = 0 := by
  rw [inner_sideNormal]; simp

theorem mem_sideNormal (q : Fin P.m) : P.p q ∈ maxFace P (sideNormal P q) := by
  rw [mem_maxFace]
  exact ⟨P.p_mem q, fun z hz => by rw [inner_sideNormal]; exact P.area_next_nonneg q hz⟩

theorem mem_sideNormal_next (q : Fin P.m) : P.p (P.next q) ∈ maxFace P (sideNormal P q) := by
  refine ⟨P.p_mem _, fun z hz => ?_⟩
  have h1 := (mem_sideNormal q).2 z hz
  have h2 := inner_sideNormal_next q
  rw [inner_sub_right] at h2
  linarith

/-- The edge normals are not all parallel. -/
theorem exists_sideNormal_cr (P : MarkedConvexPolygon) :
    ∃ a b, cr (sideNormal P a) (sideNormal P b) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hm := P.three_le
  let z : Fin P.m := ⟨0, by omega⟩
  have step : ∀ q, aff (sideNormal P z) (inner ℝ (sideNormal P z) (P.p z)) (P.p q) = 0 →
      aff (sideNormal P z) (inner ℝ (sideNormal P z) (P.p z)) (P.p (P.next q)) = 0 := by
    intro q hq
    obtain ⟨c, hc⟩ := parallel_of_cr (sideNormal_ne q) (hno q z)
    have h := inner_sideNormal_next q
    have h' : inner ℝ (sideNormal P z) (P.p q - P.p (P.next q)) = 0 := by
      rw [hc, real_inner_smul_left, h, mul_zero]
    rw [inner_sub_right] at h'
    simp only [aff] at hq ⊢; linarith
  have all : ∀ (i : ℕ) (hi : i < P.m),
      aff (sideNormal P z) (inner ℝ (sideNormal P z) (P.p z)) (P.p ⟨i, hi⟩) = 0 := by
    intro i
    induction i with
    | zero => intro hi; simp [aff, z]
    | succ i ih =>
      intro hi
      have := step _ (ih (by omega))
      have e : P.next ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
        apply Fin.ext; rw [P.next_val]; simp only; rw [ite_eq_right (by omega)]
      rwa [e] at this
  obtain ⟨i, j, l, hijl⟩ := P.not_collinear
  exact sideNormal_ne z (aff_eq_zero_of_three hijl (all i i.2) (all j j.2) (all l l.2)).1

/-- This finds the corners of the parallelogram in the case that all sides are parallel to one of two
directions. -/
theorem exists_corner {ξ η : Plane} (h : cr ξ η ≠ 0)
    (hN : ∀ q, cr ξ (sideNormal P q) = 0 ∨ cr η (sideNormal P q) = 0) :
    ∃ p, p ∈ maxFace P ξ ∧ p ∈ maxFace P η := by
  have hξ : ξ ≠ 0 := by rintro rfl; simp [cr] at h
  have hη : η ≠ 0 := by rintro rfl; simp [cr] at h
  -- a listed point at which the sum is maximal
  obtain ⟨q, -, hq⟩ := Finset.univ.exists_max_image (fun q => inner ℝ (ξ + η) (P.p q))
    (univ_nonempty_boundary P)
  have hq : ∀ r, inner ℝ (ξ + η) (P.p r) ≤ inner ℝ (ξ + η) (P.p q) := fun r =>
    hq r (Finset.mem_univ r)
  -- an edge at the point, orthogonal to one of the two vectors
  have edge : ∀ (ξ η : Plane), cr ξ η ≠ 0 → ∀ (e : Fin P.m), e = q ∨ P.next e = q →
      (∀ r, inner ℝ (ξ + η) (P.p r) ≤ inner ℝ (ξ + η) (P.p q)) →
      cr ξ (sideNormal P e) = 0 → ∃ c : ℝ, c ≠ 0 ∧ sideNormal P e = c • ξ ∧
        ∃ r, inner ℝ ξ (P.p r) = inner ℝ ξ (P.p q) ∧ inner ℝ η (P.p r) < inner ℝ η (P.p q) := by
    intro ξ η h e he hq hc
    have hξ : ξ ≠ 0 := by rintro rfl; simp [cr] at h
    obtain ⟨c, hc⟩ := parallel_of_cr hξ hc
    have hc0 : c ≠ 0 := by rintro rfl; exact sideNormal_ne e (by rw [hc, zero_smul])
    refine ⟨c, hc0, hc, ?_⟩
    have h1 := inner_sideNormal_next e
    rw [hc, real_inner_smul_left] at h1
    have h1 := (mul_eq_zero.1 h1).resolve_left hc0
    have hne : inner ℝ η (P.p e - P.p (P.next e)) ≠ 0 := fun h2 =>
      P.p_ne (P.next_ne e).symm (sub_eq_zero.1 (eq_zero_of_inner h h1 h2))
    rw [inner_sub_right] at h1 hne
    rcases he with rfl | he
    · refine ⟨P.next e, by linarith, ?_⟩
      have := hq (P.next e)
      rw [inner_add_left, inner_add_left] at this
      exact lt_of_le_of_ne (by linarith) fun h => hne (by linarith)
    · refine ⟨e, by rw [← he]; linarith, ?_⟩
      have := hq e
      rw [inner_add_left, inner_add_left] at this
      rw [← he] at this ⊢
      exact lt_of_le_of_ne (by linarith) fun h => hne (by linarith)
  -- the normals of the two edges at the point
  have m1 := mem_sideNormal q
  have m2 : P.p q ∈ maxFace P (sideNormal P (P.prev q)) := by
    have := mem_sideNormal_next (P := P) (P.prev q); rwa [P.next_prev] at this
  -- one vector is maximal at the point as soon as an edge with that normal ends there
  have good : ∀ (ξ η : Plane) (c : ℝ), cr ξ η ≠ 0 → c ≠ 0 → P.p q ∈ maxFace P (c • ξ) →
      (∃ r, inner ℝ η (P.p r) = inner ℝ η (P.p q) ∧ inner ℝ ξ (P.p r) < inner ℝ ξ (P.p q)) →
      P.p q ∈ maxFace P ξ := by
    rintro ξ η c - hc hm ⟨r, -, hr⟩
    have h1 := hm.2 _ (P.p_mem r)
    rw [real_inner_smul_left, real_inner_smul_left] at h1
    have hc : 0 < c := by
      rcases lt_or_gt_of_ne hc with hc | hc
      · nlinarith
      · exact hc
    have := maxFace_smul (inv_pos.2 hc).le hm
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have h' : cr η ξ ≠ 0 := by
    intro h0; apply h; simp only [cr] at *; linarith
  have hq' : ∀ r, inner ℝ (η + ξ) (P.p r) ≤ inner ℝ (η + ξ) (P.p q) := by
    simpa only [add_comm η ξ] using hq
  -- two edges with the same direction are impossible
  have same : ∀ (ξ η : Plane), cr ξ η ≠ 0 →
      (∀ r, inner ℝ (ξ + η) (P.p r) ≤ inner ℝ (ξ + η) (P.p q)) →
      cr ξ (sideNormal P q) = 0 → cr ξ (sideNormal P (P.prev q)) = 0 → False := by
    intro ξ η h hq h1 h2
    have hξ : ξ ≠ 0 := by rintro rfl; simp [cr] at h
    obtain ⟨c, hc0, hc, -⟩ := edge ξ η h q (Or.inl rfl) hq h1
    obtain ⟨c', hc0', hc', -⟩ := edge ξ η h (P.prev q) (Or.inr (P.next_prev q)) hq h2
    -- the two neighbours are on the same side, so the areas have opposite signs
    have e1 := inner_sideNormal_next q
    have e2 := inner_sideNormal_next (P.prev q)
    rw [P.next_prev] at e2
    rw [hc, real_inner_smul_left] at e1
    rw [hc', real_inner_smul_left] at e2
    have e1 := (mul_eq_zero.1 e1).resolve_left hc0
    have e2 := (mul_eq_zero.1 e2).resolve_left hc0'
    have k1 := hq (P.next q)
    have k2 := hq (P.prev q)
    obtain ⟨o, ho⟩ := P.interior_nonempty
    have a1 := P.area_next_pos q ho
    have a2 := P.area_next_pos (P.prev q) ho
    rw [P.next_prev] at a2
    simp only [inner_plane, PiLp.sub_apply, PiLp.add_apply, signedArea, cr] at *
    generalize P.p q 0 = x at *
    generalize P.p q 1 = y at *
    generalize P.p (P.next q) 0 = x1 at *
    generalize P.p (P.next q) 1 = y1 at *
    generalize P.p (P.prev q) 0 = x2 at *
    generalize P.p (P.prev q) 1 = y2 at *
    have hp : 0 < ξ 0 * ξ 0 + ξ 1 * ξ 1 := by
      rw [← inner_plane]; exact real_inner_self_pos.2 hξ
    set Δ := ξ 0 * η 1 - ξ 1 * η 0
    set T := ξ 0 * (o 0 - x) + ξ 1 * (o 1 - y)
    -- `n2` times the vectors from the point to its neighbours are `s (-ξ₁, ξ₀)` and `t (-ξ₁, ξ₀)`
    set n2 := ξ 0 * ξ 0 + ξ 1 * ξ 1
    have s1 : n2 * (x1 - x) = -ξ 1 * (ξ 0 * (y1 - y) - ξ 1 * (x1 - x)) := by
      simp only [n2]; linear_combination -ξ 0 * e1
    have s2 : n2 * (y1 - y) = ξ 0 * (ξ 0 * (y1 - y) - ξ 1 * (x1 - x)) := by
      simp only [n2]; linear_combination -ξ 1 * e1
    have t1 : n2 * (x2 - x) = -ξ 1 * (ξ 0 * (y2 - y) - ξ 1 * (x2 - x)) := by
      simp only [n2]; linear_combination ξ 0 * e2
    have t2 : n2 * (y2 - y) = ξ 0 * (ξ 0 * (y2 - y) - ξ 1 * (x2 - x)) := by
      simp only [n2]; linear_combination ξ 1 * e2
    set s := ξ 0 * (y1 - y) - ξ 1 * (x1 - x)
    set t := ξ 0 * (y2 - y) - ξ 1 * (x2 - x)
    have b1 : 0 < -(s * T) := by
      have : n2 * ((x1 - x) * (o 1 - y) - (y1 - y) * (o 0 - x)) = -(s * T) := by
        simp only [T]; linear_combination (o 1 - y) * s1 - (o 0 - x) * s2
      rw [← this]; positivity
    have b2 : 0 < t * T := by
      have : n2 * ((x - x2) * (o 1 - y2) - (y - y2) * (o 0 - x2)) = t * T := by
        simp only [T]; linear_combination -(o 1 - y) * t1 + (o 0 - x) * t2
      rw [← this]; positivity
    have g1 : s * Δ ≤ 0 := by
      have : n2 * (η 0 * (x1 - x) + η 1 * (y1 - y)) = s * Δ := by
        simp only [Δ]; linear_combination η 0 * s1 + η 1 * s2
      rw [← this]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    have g2 : t * Δ ≤ 0 := by
      have : n2 * (η 0 * (x2 - x) + η 1 * (y2 - y)) = t * Δ := by
        simp only [Δ]; linear_combination η 0 * t1 + η 1 * t2
      rw [← this]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    have hΔ : 0 < Δ * Δ := mul_self_pos.2 h
    have hTT : 0 < T * T := by
      have : T ≠ 0 := by rintro h; rw [h] at b2; simp at b2
      exact mul_self_pos.2 this
    have p1 : 0 ≤ (s * Δ) * (t * Δ) := mul_nonneg_of_nonpos_of_nonpos g1 g2
    have p2 : 0 < -(s * T) * (t * T) := mul_pos b1 b2
    have p3 : 0 ≤ (s * t) * (Δ * Δ) := by linarith
    have p4 : 0 < -(s * t) * (T * T) := by linarith
    have p5 := nonneg_of_mul_nonneg_left p3 hΔ
    have p6 := (mul_pos_iff_of_pos_right hTT).1 p4
    linarith
  rcases hN q with a | a <;> rcases hN (P.prev q) with b | b
  · exact (same ξ η h hq a b).elim
  · obtain ⟨c, hc0, hc, hr⟩ := edge ξ η h q (Or.inl rfl) hq a
    obtain ⟨c', hc0', hc', hr'⟩ := edge η ξ h' (P.prev q) (Or.inr (P.next_prev q)) hq' b
    exact ⟨P.p q, good ξ η c h hc0 (hc ▸ m1) hr', good η ξ c' h' hc0' (hc' ▸ m2) hr⟩
  · obtain ⟨c, hc0, hc, hr⟩ := edge η ξ h' q (Or.inl rfl) hq' a
    obtain ⟨c', hc0', hc', hr'⟩ := edge ξ η h (P.prev q) (Or.inr (P.next_prev q)) hq b
    exact ⟨P.p q, good ξ η c' h hc0' (hc' ▸ m2) hr, good η ξ c h' hc0 (hc ▸ m1) hr'⟩
  · exact (same η ξ h' hq' a b).elim

end LinearConstraintsConnectedFibresAllDrawings
