/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Combi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

/-!
# Harmonic drawings

Let the triangulated disk have no dividing edge and at least one interior vertex. For positive
transition weights on all edges at the interior vertices, with sum one at each interior vertex, the
matrix of hitting weights of the boundary vertices is positive and continuous in the weights. It
gives the harmonic extension of boundary values, in particular the harmonic positions of the
interior vertices.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

variable {P : MarkedConvexPolygon} {T : TriangulatedDisk P}

/-- The transition weights of a walk on the vertices that stops at the boundary. -/
abbrev Weights (T : TriangulatedDisk P) : Type := Fin T.n → Fin P.m ⊕ Fin T.n → ℝ

/-- The weights at an interior vertex are positive exactly at its neighbours and have sum one. -/
structure IsWalk (q : Weights T) : Prop where
  pos : ∀ i v, T.graph.Adj (Sum.inr i) v → 0 < q i v
  zero : ∀ i v, ¬ T.graph.Adj (Sum.inr i) v → q i v = 0
  sum : ∀ i, ∑ v, q i v = 1

theorem IsWalk.nonneg {q : Weights T} (hq : IsWalk q) (i : Fin T.n) (v : Fin P.m ⊕ Fin T.n) :
    0 ≤ q i v := by
  by_cases h : T.graph.Adj (Sum.inr i) v
  exacts [(hq.pos i v h).le, (hq.zero i v h).ge]

theorem convex_isWalk : Convex ℝ {q : Weights T | IsWalk q} := by
  intro q hq r hr a b ha hb hab
  refine ⟨fun i v h => ?_, fun i v h => ?_, fun i => ?_⟩
  · have h1 := hq.pos i v h
    have h2 := hr.pos i v h
    change 0 < a * q i v + b * r i v
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa
    · nlinarith [mul_pos ha h1, mul_nonneg hb h2.le]
  · change a * q i v + b * r i v = 0
    rw [hq.zero i v h, hr.zero i v h]; ring
  · change ∑ v, (a * q i v + b * r i v) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.sum, hr.sum]; linarith

/-- The value at each interior vertex is the mean of the values at its neighbours. -/
def Harmonic (q : Weights T) (u : Fin P.m ⊕ Fin T.n → ℝ) : Prop :=
  ∀ i, u (Sum.inr i) = ∑ v, q i v * u v

/-- If a harmonic function attains a bound for its neighbours at a vertex, they all attain it. -/
theorem Harmonic.eq_of_le {q : Weights T} (hq : IsWalk q) {u : Fin P.m ⊕ Fin T.n → ℝ}
    (hu : Harmonic q u) {i : Fin T.n} (h : ∀ v, T.graph.Adj (Sum.inr i) v → u v ≤ u (Sum.inr i))
    {v : Fin P.m ⊕ Fin T.n} (hv : T.graph.Adj (Sum.inr i) v) : u v = u (Sum.inr i) := by
  by_contra hne
  have h1 : ∑ v, q i v * u v < ∑ v, q i v * u (Sum.inr i) := by
    refine Finset.sum_lt_sum (fun w _ => ?_) ⟨v, Finset.mem_univ _, ?_⟩
    · by_cases hw : T.graph.Adj (Sum.inr i) w
      · exact mul_le_mul_of_nonneg_left (h w hw) (hq.nonneg i w)
      · rw [hq.zero i w hw, zero_mul, zero_mul]
    · exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (h v hv) hne) (hq.pos i v hv)
  rw [← Finset.sum_mul, hq.sum, one_mul, ← hu i] at h1
  exact lt_irrefl _ h1

theorem Harmonic.neg {q : Weights T} {u : Fin P.m ⊕ Fin T.n → ℝ} (hu : Harmonic q u) :
    Harmonic q fun v => -u v := fun i => by
  simp only [hu i, mul_neg, Finset.sum_neg_distrib]

theorem Harmonic.sub {q : Weights T} {u v : Fin P.m ⊕ Fin T.n → ℝ} (hu : Harmonic q u)
    (hv : Harmonic q v) : Harmonic q fun x => u x - v x := fun i => by
  simp only [hu i, hv i, mul_sub, Finset.sum_sub_distrib]

/-- A neighbour with a larger value forces a neighbour with a smaller one. -/
theorem Harmonic.exists_lt {q : Weights T} (hq : IsWalk q) {u : Fin P.m ⊕ Fin T.n → ℝ}
    (hu : Harmonic q u) {i : Fin T.n} {v : Fin P.m ⊕ Fin T.n} (hv : T.graph.Adj (Sum.inr i) v)
    (h : u (Sum.inr i) < u v) : ∃ w, T.graph.Adj (Sum.inr i) w ∧ u w < u (Sum.inr i) := by
  by_contra hno
  push Not at hno
  have := hu.neg.eq_of_le hq (i := i) (fun w hw => neg_le_neg (hno w hw)) hv
  simp only [neg_inj] at this
  exact h.ne' this

section

variable (hN : NoDividingEdge T) (hn : 0 < T.n)
include hN hn

/-- The maximum principle. -/
theorem Harmonic.lt_of_boundary {q : Weights T} (hq : IsWalk q) {u : Fin P.m ⊕ Fin T.n → ℝ}
    (hu : Harmonic q u) {c : ℝ} (h : ∀ b, u (Sum.inl b) ≤ c) (h' : ∃ b, u (Sum.inl b) < c)
    (i : Fin T.n) : u (Sum.inr i) < c := by
  by_contra hi
  push Not at hi
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => u (Sum.inr i)) ⟨i, Finset.mem_univ _⟩
  have hjc : c ≤ u (Sum.inr j) := hi.trans (hj i (Finset.mem_univ _))
  have hall : ∀ v, u v ≤ u (Sum.inr j) := by
    rintro (b | k)
    exacts [(h b).trans hjc, hj k (Finset.mem_univ _)]
  have hS := TriangulatedDisk.interior_connected hN hn (S := {k | u (Sum.inr k) = u (Sum.inr j)})
    ⟨j, rfl⟩ (fun k hk l hkl => by
      have hk : u (Sum.inr k) = u (Sum.inr j) := hk
      have := hu.eq_of_le hq (fun v _ => by rw [hk]; exact hall v) hkl
      exact this.trans hk)
  obtain ⟨b, hb⟩ := h'
  obtain ⟨k, hk⟩ := TriangulatedDisk.boundary_apex hN hn b
  have h1 : u (Sum.inr k) = u (Sum.inr j) := hS k
  have h2 := hu.eq_of_le hq (i := k) (v := Sum.inl b) (fun v _ => by rw [h1]; exact hall v)
    hk.rot.rot.adj
  linarith

theorem Harmonic.le_of_boundary {q : Weights T} (hq : IsWalk q) {u : Fin P.m ⊕ Fin T.n → ℝ}
    (hu : Harmonic q u) {c : ℝ} (h : ∀ b, u (Sum.inl b) ≤ c) (i : Fin T.n) :
    u (Sum.inr i) ≤ c := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  exact hu.lt_of_boundary hN hn hq (fun b => (h b).trans (by linarith))
    ⟨⟨0, by have := P.three_le; omega⟩, by have := h ⟨0, by have := P.three_le; omega⟩; linarith⟩ i

/-- A harmonic function is determined by its boundary values. -/
theorem Harmonic.unique {q : Weights T} (hq : IsWalk q) {u v : Fin P.m ⊕ Fin T.n → ℝ}
    (hu : Harmonic q u) (hv : Harmonic q v) (h : ∀ b, u (Sum.inl b) = v (Sum.inl b)) : u = v := by
  funext x
  rcases x with b | i
  · exact h b
  · have h1 := (hu.sub hv).le_of_boundary hN hn hq (c := 0) (fun b => by simp [h b]) i
    have h2 := (hv.sub hu).le_of_boundary hN hn hq (c := 0) (fun b => by simp [h b]) i
    linarith

end

/-- The matrix `1 - Q` of the walk between interior vertices. -/
def walkMatrix (q : Weights T) : Matrix (Fin T.n) (Fin T.n) ℝ :=
  1 - Matrix.of fun i j => q i (Sum.inr j)

/-- The hitting weights of the boundary vertices. -/
def hit (q : Weights T) : Matrix (Fin T.n) (Fin P.m) ℝ :=
  (walkMatrix q)⁻¹ * Matrix.of fun i b => q i (Sum.inl b)

/-- The harmonic extension of boundary values. -/
def extend (q : Weights T) (g : Fin P.m → ℝ) : Fin P.m ⊕ Fin T.n → ℝ :=
  Sum.elim g fun i => ∑ b, hit q i b * g b

/-- The harmonic positions of the interior vertices. -/
def harmonicPos (q : Weights T) (i : Fin T.n) : Plane := ∑ b, hit q i b • P.p b

section

variable (hN : NoDividingEdge T) (hn : 0 < T.n)
include hN hn

theorem isUnit_walkMatrix {q : Weights T} (hq : IsWalk q) : IsUnit (walkMatrix q).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hx0
  let u : Fin P.m ⊕ Fin T.n → ℝ := Sum.elim 0 x
  have hu : Harmonic q u := by
    intro i
    have := congrFun hx i
    rw [walkMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply,
      sub_eq_zero] at this
    simp only [u, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    exact this
  have h0 : Harmonic q (fun _ : Fin P.m ⊕ Fin T.n => (0 : ℝ)) := fun i => by simp
  have := hu.unique hN hn hq h0 (fun b => rfl)
  funext i
  exact congrFun this (Sum.inr i)

theorem harmonic_extend {q : Weights T} (hq : IsWalk q) (g : Fin P.m → ℝ) :
    Harmonic q (extend q g) := by
  intro i
  have hA : walkMatrix q * hit q = Matrix.of fun i b => q i (Sum.inl b) := by
    rw [hit, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_walkMatrix hN hn hq),
      Matrix.one_mul]
  have h1 : ∀ b, hit q i b = q i (Sum.inl b) + ∑ j, q i (Sum.inr j) * hit q j b := by
    intro b
    have := congrFun (congrFun hA i) b
    rw [walkMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply] at this
    simp only [Matrix.of_apply] at this
    linarith
  simp only [extend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [h1 _, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem hit_pos {q : Weights T} (hq : IsWalk q) (i : Fin T.n) (b : Fin P.m) : 0 < hit q i b := by
  classical
  have hu := (harmonic_extend hN hn hq (Pi.single b 1)).neg
  have := hu.lt_of_boundary hN hn hq (c := 0) (fun r => ?_) ⟨b, ?_⟩ i
  · simpa [extend, Pi.single_apply] using this
  · by_cases h : r = b
    · subst h; simp [extend]
    · simp [extend, h]
  · simp [extend]

theorem hit_sum {q : Weights T} (hq : IsWalk q) (i : Fin T.n) : ∑ b, hit q i b = 1 := by
  have h1 : Harmonic q (fun _ : Fin P.m ⊕ Fin T.n => (1 : ℝ)) := fun i => by simp [hq.sum]
  have := (harmonic_extend hN hn hq fun _ => 1).unique hN hn hq h1 fun b => rfl
  simpa [extend] using congrFun this (Sum.inr i)

theorem harmonicPos_mem {q : Weights T} (hq : IsWalk q) (i : Fin T.n) :
    harmonicPos q i ∈ interior P.carrier :=
  P.mem_interior_of_pos (hit_pos hN hn hq i) (hit_sum hN hn hq i)

/-- Affine functions of the harmonic positions are harmonic. -/
theorem harmonic_aff {q : Weights T} (hq : IsWalk q) (w : Plane) (c : ℝ) :
    Harmonic q fun v => aff w c (vertexPosition T (harmonicPos q) v) := by
  have : (fun v => aff w c (vertexPosition T (harmonicPos q) v)) =
      extend q fun b => aff w c (P.p b) := by
    funext v
    rcases v with b | i
    · rfl
    · simp only [vertexPosition, Sum.elim_inr, extend, harmonicPos]
      rw [aff_sum _ _ _ (hit_sum hN hn hq i)]
  rw [this]
  exact harmonic_extend hN hn hq _

theorem harmonicPos_eq {q : Weights T} (hq : IsWalk q) (i : Fin T.n) :
    harmonicPos q i = ∑ v, q i v • vertexPosition T (harmonicPos q) v := by
  have key : ∀ w : Plane, inner ℝ w (harmonicPos q i) =
      inner ℝ w (∑ v, q i v • vertexPosition T (harmonicPos q) v) := by
    intro w
    have := harmonic_aff hN hn hq w 0 i
    simpa [aff, vertexPosition, inner_sum, inner_add_right, inner_smul_right] using this
  exact ext_inner_left ℝ key

/-- The harmonic positions are the only ones that are means of the neighbouring positions. -/
theorem eq_harmonicPos {q : Weights T} (hq : IsWalk q) {x : Fin T.n → Plane}
    (hx : ∀ i, x i = ∑ v, q i v • vertexPosition T x v) : x = harmonicPos q := by
  funext i
  refine ext_inner_left ℝ fun w => ?_
  have h1 : Harmonic q fun v => aff w 0 (vertexPosition T x v) := by
    intro i
    change aff w 0 (x i) = _
    rw [hx i, aff_sum _ _ _ (hq.sum i)]
  have := congrFun (h1.unique hN hn hq (harmonic_aff hN hn hq w 0) fun b => rfl) (Sum.inr i)
  simpa [aff, vertexPosition] using this

/-- Change of the boundary weights: positions with weights `hit q i b * t b` are harmonic for
another walk with positive weights. -/
theorem exists_walk_tilt {q : Weights T} (hq : IsWalk q) {t : Fin P.m → ℝ} (ht : ∀ b, 0 < t b) :
    ∃ r : Weights T, IsWalk r ∧ ∀ i, harmonicPos r i =
      (∑ b, hit q i b * t b)⁻¹ • ∑ b, (hit q i b * t b) • P.p b := by
  have hne : (Finset.univ : Finset (Fin P.m)).Nonempty :=
    ⟨⟨0, by have := P.three_le; omega⟩, Finset.mem_univ _⟩
  set h := extend q t with hh
  have hharm : Harmonic q h := harmonic_extend hN hn hq t
  have hpos : ∀ v, 0 < h v := by
    rintro (b | i)
    · exact ht b
    · exact Finset.sum_pos (fun b _ => mul_pos (hit_pos hN hn hq i b) (ht b)) hne
  let r : Weights T := fun i v => q i v * h v / h (Sum.inr i)
  have hr : IsWalk r := by
    refine ⟨fun i v hv => ?_, fun i v hv => ?_, fun i => ?_⟩
    · exact div_pos (mul_pos (hq.pos i v hv) (hpos v)) (hpos _)
    · simp only [r, hq.zero i v hv, zero_mul, zero_div]
    · rw [← Finset.sum_div, ← hharm i, div_self (hpos _).ne']
  refine ⟨r, hr, fun i => ?_⟩
  let x : Fin T.n → Plane := fun i =>
    (∑ b, hit q i b * t b)⁻¹ • ∑ b, (hit q i b * t b) • P.p b
  have hx : ∀ v, h v • vertexPosition T x v = Sum.elim (fun b => t b • P.p b)
      (fun i => ∑ b, (hit q i b * t b) • P.p b) v := by
    rintro (b | i)
    · rfl
    · exact smul_inv_smul₀ (hpos (Sum.inr i)).ne' _
  refine (congrFun (eq_harmonicPos hN hn hr (x := x) fun i => ?_) i).symm
  have h1 : ∑ v, r i v • vertexPosition T x v =
      (h (Sum.inr i))⁻¹ • ∑ v, q i v • (h v • vertexPosition T x v) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [r, smul_smul]; congr 1; ring
  rw [h1]
  change (h (Sum.inr i))⁻¹ • _ = _
  congr 1
  refine ext_inner_left ℝ fun w => ?_
  have := harmonic_extend hN hn hq (fun b => t b * inner ℝ w (P.p b)) i
  simp only [extend, Sum.elim_inr, Fintype.sum_sum_type, Sum.elim_inl] at this
  simp only [hx, inner_sum, inner_add_right, inner_smul_right, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr,
    mul_assoc]
  exact this

theorem continuous_hit {Z : Type*} [TopologicalSpace Z] {q : Z → Weights T} (hq : Continuous q)
    (hw : ∀ z, IsWalk (q z)) (i : Fin T.n) (b : Fin P.m) : Continuous fun z => hit (q z) i b := by
  have h1 : ∀ i v, Continuous fun z => q z i v := fun i v => by fun_prop
  have hM : Continuous fun z => walkMatrix (q z) :=
    continuous_const.sub (continuous_matrix fun i j => h1 i _)
  have hI : Continuous fun z => (walkMatrix (q z))⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hM.matrix_det.inv₀ fun z => (isUnit_walkMatrix hN hn (hw z)).ne_zero).smul
      hM.matrix_adjugate
  have hC : Continuous fun z => (Matrix.of fun i b => q z i (Sum.inl b) :
      Matrix (Fin T.n) (Fin P.m) ℝ) := continuous_matrix fun i j => h1 i _
  exact (hI.matrix_mul hC).matrix_elem i b

theorem continuous_harmonicPos {Z : Type*} [TopologicalSpace Z] {q : Z → Weights T}
    (hq : Continuous q) (hw : ∀ z, IsWalk (q z)) : Continuous fun z => harmonicPos (q z) :=
  continuous_pi fun i => continuous_finsetSum _ fun b _ =>
    (continuous_hit hN hn hq hw i b).smul continuous_const

end

end LinearConstraintsConnectedFibresAllDrawings
