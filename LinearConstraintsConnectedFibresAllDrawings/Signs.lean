/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Harmonic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Signs of affine functions on a harmonic drawing

Let the triangulated disk have no dividing edge and at least one interior vertex, and place the
interior vertices at the harmonic positions of a walk with positive weights. A nonconstant affine
function with a zero inside the polygon, evaluated at the drawn vertices, is zero on no whole
triangle, and has opposite signs at the two apexes of an edge on which it is zero. So the drawn
triangles are nondegenerate, and the two triangles at an edge lie on opposite sides of it.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

variable {P : MarkedConvexPolygon} {T : TriangulatedDisk P}

/-- `x` and `y` are joined by a walk with all its vertices in `N`. -/
def Reach (T : TriangulatedDisk P) (N : Set (Fin P.m ⊕ Fin T.n)) (x y : Fin P.m ⊕ Fin T.n) : Prop :=
  ∃ w : T.graph.Walk x y, ∀ z ∈ w.support, z ∈ N

namespace Reach

variable {N N' : Set (Fin P.m ⊕ Fin T.n)} {x y z : Fin P.m ⊕ Fin T.n}

theorem refl (h : x ∈ N) : Reach T N x x := ⟨.nil, by simpa⟩

theorem trans (h : Reach T N x y) (h' : Reach T N y z) : Reach T N x z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨w.append w', fun v hv => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  exact hv.elim (hw v) (hw' v)

theorem symm (h : Reach T N x y) : Reach T N y x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa using hw⟩

theorem step (h : T.graph.Adj x y) (hx : x ∈ N) (hy : y ∈ N) : Reach T N x y :=
  ⟨.cons h .nil, by simp [hx, hy]⟩

theorem mono (h : Reach T N x y) (hN : N ⊆ N') : Reach T N' x y := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun v hv => hN (hw v hv)⟩

theorem right_mem (h : Reach T N x y) : y ∈ N := by
  obtain ⟨w, hw⟩ := h
  exact hw _ w.end_mem_support

end Reach

theorem adj_next (q : Fin P.m) : T.graph.Adj (Sum.inl q) (Sum.inl (P.next q)) :=
  ⟨fun h => P.next_ne q (Sum.inl_injective h).symm, T.boundary_edge q⟩

/-- Boundary vertices are joined along the boundary. -/
theorem reach_arc {N : Set (Fin P.m ⊕ Fin T.n)} {q r : Fin P.m} (hqr : q ≤ r)
    (h : ∀ s, q ≤ s → s ≤ r → Sum.inl s ∈ N) : Reach T N (Sum.inl q) (Sum.inl r) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r.val = q.val + k := ⟨r.val - q.val, by have := Fin.le_def.1 hqr; omega⟩
  induction k generalizing r with
  | zero =>
    obtain rfl : r = q := Fin.ext hk
    exact Reach.refl (h _ le_rfl le_rfl)
  | succ k ih =>
    have hr := r.2
    let s : Fin P.m := ⟨q.val + k, by omega⟩
    have hs : P.next s = r := Fin.ext (by
      rw [P.next_val]
      change (if q.val + k + 1 = P.m then 0 else q.val + k + 1) = _
      split_ifs <;> omega)
    have hsr : s ≤ r := Fin.le_def.2 (by change q.val + k ≤ _; omega)
    have hqs : q ≤ s := Fin.le_def.2 (by change _ ≤ q.val + k; omega)
    refine (ih hqs (fun t h1 h2 => h t h1 (h2.trans hsr)) rfl).trans ?_
    have := Reach.step (N := N) (adj_next (T := T) s) (h _ hqs hsr)
      (by rw [hs]; exact h _ hqr le_rfl)
    rwa [hs] at this

section

variable (hN : NoDividingEdge T) (hn : 0 < T.n) {q : Weights T} (hq : IsWalk q) {w : Plane} {c : ℝ}
  (hw : w ≠ 0) (ho : ∃ o ∈ interior P.carrier, aff w c o = 0)

/-- The affine function at the drawn vertices. -/
def drawnAff (q : Weights T) (w : Plane) (c : ℝ) (v : Fin P.m ⊕ Fin T.n) : ℝ :=
  aff w c (vertexPosition T (harmonicPos q) v)

theorem drawnAff_neg (q : Weights T) (w : Plane) (c : ℝ) (v : Fin P.m ⊕ Fin T.n) :
    drawnAff q (-w) (-c) v = -drawnAff q w c v := by
  simp [drawnAff, aff]; ring

theorem reach_boundary_pos {x y : Fin P.m} (hx : 0 < drawnAff q w c (Sum.inl x))
    (hy : 0 < drawnAff q w c (Sum.inl y)) :
    Reach T {v | 0 < drawnAff q w c v} (Sum.inl x) (Sum.inl y) := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  by_cases h1 : ∀ s, x ≤ s → s ≤ y → 0 < drawnAff q w c (Sum.inl s)
  · exact reach_arc hxy h1
  push Not at h1
  obtain ⟨s, hs1, hs2, hs⟩ := h1
  have hsx : s ≠ x := by rintro rfl; linarith
  have hsy : s ≠ y := by rintro rfl; linarith
  have h2 : ∀ t, (t < x ∨ y < t) → 0 < drawnAff q w c (Sum.inl t) := by
    intro t ht
    by_contra hneg
    push Not at hneg
    refine P.no_alternation (q := x) (r := s) (s := y) (t := t) ?_ ?_ hx hs hy hneg <;>
    · simp only [MarkedConvexPolygon.Cyc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *; omega
  have hm := P.three_le
  let z : Fin P.m := ⟨0, by omega⟩
  let l : Fin P.m := ⟨P.m - 1, by omega⟩
  have hlz : P.next l = z := Fin.ext (by
    rw [P.next_val]; change (if P.m - 1 + 1 = P.m then 0 else P.m - 1 + 1) = 0
    split_ifs <;> omega)
  have hz : ∀ t, t ≤ x → 0 < drawnAff q w c (Sum.inl t) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    exacts [hx, h2 t (Or.inl ht)]
  have hl : ∀ t, y ≤ t → 0 < drawnAff q w c (Sum.inl t) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    exacts [hy, h2 t (Or.inr ht)]
  have hzx : z ≤ x := Fin.le_def.2 (Nat.zero_le _)
  have hyl : y ≤ l := Fin.le_def.2 (by change _ ≤ P.m - 1; have := y.2; omega)
  have r1 : Reach T {v | 0 < drawnAff q w c v} (Sum.inl z) (Sum.inl x) :=
    reach_arc hzx fun s _ h => hz s h
  have r2 : Reach T {v | 0 < drawnAff q w c v} (Sum.inl y) (Sum.inl l) :=
    reach_arc hyl fun s h _ => hl s h
  have r3 : Reach T {v | 0 < drawnAff q w c v} (Sum.inl l) (Sum.inl z) := by
    have := Reach.step (N := {v | 0 < drawnAff q w c v}) (adj_next (T := T) l) (hl l hyl)
      (by rw [hlz]; exact hz z hzx)
    rwa [hlz] at this
  exact (r2.trans (r3.trans r1)).symm

include hN hn hq

theorem harmonic_drawnAff : Harmonic q (drawnAff q w c) := harmonic_aff hN hn hq w c

/-- A vertex with a positive value is joined to the boundary through positive values. -/
theorem reach_boundary {v : Fin P.m ⊕ Fin T.n} (hv : 0 < drawnAff q w c v) :
    ∃ b, Reach T {v | 0 < drawnAff q w c v} v (Sum.inl b) := by
  classical
  by_contra hno
  push Not at hno
  set N := {v | 0 < drawnAff q w c v}
  have hu := harmonic_drawnAff hN hn hq (w := w) (c := c)
  rcases v with b | i
  · exact hno b (Reach.refl hv)
  obtain ⟨j, hj, hmax⟩ :=
    (Finset.univ.filter fun j => Reach T N (Sum.inr i) (Sum.inr j)).exists_max_image
    (fun j => drawnAff q w c (Sum.inr j)) ⟨i, by simpa using Reach.refl (N := N) hv⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
  have hjpos : 0 < drawnAff q w c (Sum.inr j) := hj.right_mem
  have step : ∀ k, Reach T N (Sum.inr i) (Sum.inr k) →
      drawnAff q w c (Sum.inr k) = drawnAff q w c (Sum.inr j) →
      ∀ v, T.graph.Adj (Sum.inr k) v → drawnAff q w c v = drawnAff q w c (Sum.inr j) ∧
        Reach T N (Sum.inr i) v := by
    intro k hk hkj v hv
    have h1 : drawnAff q w c v = drawnAff q w c (Sum.inr k) := by
      refine hu.eq_of_le hq (fun v hv => ?_) hv
      rw [hkj]
      by_cases hvN : v ∈ N
      · have hr := hk.trans (Reach.step hv hk.right_mem hvN)
        rcases v with b | l
        · exact absurd hr (hno b)
        · exact hmax l hr
      · exact (not_lt.1 hvN).trans hjpos.le
    refine ⟨h1.trans hkj, hk.trans (Reach.step hv hk.right_mem ?_)⟩
    change 0 < _
    rw [h1, hkj]; exact hjpos
  have hall := TriangulatedDisk.interior_connected hN hn
    (S := {k | Reach T N (Sum.inr i) (Sum.inr k) ∧
      drawnAff q w c (Sum.inr k) = drawnAff q w c (Sum.inr j)}) ⟨j, hj, rfl⟩
    (fun k hk l hkl => (step k hk.1 hk.2 _ hkl).symm)
  obtain ⟨k, hk⟩ := TriangulatedDisk.boundary_apex hN hn ⟨0, by have := P.three_le; omega⟩
  exact hno _ (step k (hall k).1 (hall k).2 _ hk.rot.rot.adj).2

theorem reach_pos {x y : Fin P.m ⊕ Fin T.n} (hx : 0 < drawnAff q w c x)
    (hy : 0 < drawnAff q w c y) : Reach T {v | 0 < drawnAff q w c v} x y := by
  obtain ⟨b, hb⟩ := reach_boundary hN hn hq hx
  obtain ⟨b', hb'⟩ := reach_boundary hN hn hq hy
  exact hb.trans ((reach_boundary_pos hb.right_mem hb'.right_mem).trans hb'.symm)

theorem reach_neg {x y : Fin P.m ⊕ Fin T.n} (hx : drawnAff q w c x < 0)
    (hy : drawnAff q w c y < 0) : Reach T {v | drawnAff q w c v < 0} x y := by
  have := reach_pos hN hn hq (w := -w) (c := -c) (x := x) (y := y)
    (by rw [drawnAff_neg]; linarith) (by rw [drawnAff_neg]; linarith)
  refine this.mono fun v hv => ?_
  have hv : 0 < drawnAff q (-w) (-c) v := hv
  rw [drawnAff_neg] at hv
  change drawnAff q w c v < 0
  linarith

include hw ho

/-- A vertex with value zero and a neighbour with a positive value has a neighbour with a negative
value. -/
theorem exists_neg_neighbour {v x : Fin P.m ⊕ Fin T.n} (hv : drawnAff q w c v = 0)
    (hvx : T.graph.Adj v x) (hx : 0 < drawnAff q w c x) :
    ∃ y, T.graph.Adj v y ∧ drawnAff q w c y < 0 := by
  rcases v with b | i
  · obtain ⟨o, hoP, ho⟩ := ho
    have h := P.neighbours_opposite (q := P.prev b) hw (by rw [P.next_prev]; exact hv) hoP ho
    rw [P.next_prev] at h
    rcases mul_neg_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact ⟨_, adj_next b, h⟩
    · refine ⟨Sum.inl (P.prev b), ?_, h⟩
      have := adj_next (T := T) (P.prev b)
      rw [P.next_prev] at this
      exact this.symm
  · obtain ⟨y, h1, h2⟩ := (harmonic_drawnAff hN hn hq (w := w) (c := c)).exists_lt hq hvx
      (by rw [hv]; exact hx)
    exact ⟨y, h1, by rwa [hv] at h2⟩

/-- The use of `separation` for `no_zero_triangle` and `opposite_signs`: the negative values form the
separating set. -/
theorem not_escape {a b c' d : Fin P.m ⊕ Fin T.n} (hc : T.Tri a b c') (hd : T.Tri a b d)
    (hcd : c' ≠ d) (ha : drawnAff q w c a = 0) (hb : drawnAff q w c b = 0)
    (hdpos : 0 < drawnAff q w c d) (r : Fin P.m) :
    ¬ Reach T {v | ¬ drawnAff q w c v < 0 ∧ v ≠ a ∧ v ≠ b} c' (Sum.inl r) := by
  rintro ⟨wc, hwc⟩
  obtain ⟨x, hx, hx'⟩ := exists_neg_neighbour hN hn hq hw ho hb hd.rot.adj hdpos
  obtain ⟨y, hy, hy'⟩ := exists_neg_neighbour hN hn hq hw ho ha hd.rot.rot.adj.symm hdpos
  obtain ⟨p, hp⟩ := reach_neg hN hn hq hx' hy'
  obtain ⟨s, wd, hwd⟩ := reach_boundary hN hn hq hdpos
  refine TriangulatedDisk.separation hc hd hcd (N := {v | drawnAff q w c v < 0}) ?_ ?_ hx' hx hy'
    hy.symm p hp wc wd hwc fun z hz => ?_
  · change ¬ drawnAff q w c a < 0; rw [ha]; exact lt_irrefl _
  · change ¬ drawnAff q w c b < 0; rw [hb]; exact lt_irrefl _
  · have hz : 0 < drawnAff q w c z := hwd z hz
    refine ⟨not_lt.2 hz.le, ?_, ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

/-- The case of a positive value at the apex next to a triangle with values zero. -/
theorem no_zero_triangle_aux {a b c' d : Fin P.m ⊕ Fin T.n} (hc : T.Tri a b c')
    (hd : T.Tri a b d) (ha : drawnAff q w c a = 0) (hb : drawnAff q w c b = 0)
    (hc0 : drawnAff q w c c' = 0) (hdpos : 0 < drawnAff q w c d) : False := by
  classical
  have hcd : c' ≠ d := by rintro rfl; linarith
  set M : Set (Fin P.m ⊕ Fin T.n) := {v | ¬ drawnAff q w c v < 0 ∧ v ≠ a ∧ v ≠ b} with hM
  have hno : ∀ r, ¬ Reach T M c' (Sum.inl r) := not_escape hN hn hq hw ho hc hd hcd ha hb hdpos
  have hposM : {v | 0 < drawnAff q w c v} ⊆ M := by
    intro v hv
    have hv : 0 < drawnAff q w c v := hv
    refine ⟨not_lt.2 hv.le, ?_, ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hcM : c' ∈ M := ⟨by rw [hc0]; exact lt_irrefl _, hc.2.2.1.symm, hc.2.1.symm⟩
  -- the values on the component `R` of `c'` are zero
  have hR0 : ∀ z, Reach T M c' z → drawnAff q w c z = 0 := by
    intro z hz
    by_contra h0
    have h1 : 0 < drawnAff q w c z := lt_of_le_of_ne (not_lt.1 hz.right_mem.1) (Ne.symm h0)
    obtain ⟨r, hr⟩ := reach_boundary hN hn hq h1
    exact hno r (hz.trans (hr.mono hposM))
  have hRint : ∀ z, Reach T M c' z → ∃ i, z = Sum.inr i := by
    rintro (r | i) hz
    · exact absurd hz (hno r)
    · exact ⟨i, rfl⟩
  have hRnb : ∀ z, Reach T M c' z → ∀ v, T.graph.Adj z v → Reach T M c' v ∨ v = a ∨ v = b := by
    intro z hz v hv
    by_contra h
    simp only [not_or] at h
    have hneg : drawnAff q w c v < 0 := by
      by_contra h'
      exact h.1 (hz.trans (Reach.step hv hz.right_mem ⟨h', h.2⟩))
    obtain ⟨i, rfl⟩ := hRint z hz
    obtain ⟨y, hy1, hy2⟩ := (harmonic_drawnAff hN hn hq (w := w) (c := c)).neg.exists_lt hq hv
      (by simp only [hR0 _ hz]; linarith)
    simp only [hR0 _ hz] at hy2
    have hy3 : 0 < drawnAff q w c y := by linarith
    have := hR0 y (hz.trans (Reach.step hy1 hz.right_mem (hposM hy3)))
    linarith
  -- count the triangles at `a` with the other vertices in `R ∪ {b}`
  let H : SimpleGraph (Fin P.m ⊕ Fin T.n) :=
    { Adj := fun x y => T.Tri a x y ∧ (Reach T M c' x ∨ x = b) ∧ (Reach T M c' y ∨ y = b)
      symm := ⟨fun x y h => ⟨h.1.rot.rot.swap, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => h.1.2.1 rfl⟩ }
  have hbR : ¬ Reach T M c' b := fun h => h.right_mem.2.2 rfl
  have haR : ¬ Reach T M c' a := fun h => h.right_mem.2.1 rfl
  have hdR : ¬ Reach T M c' d := fun h => by have := hR0 d h; linarith
  have hdb : H.degree b = 1 := by
    rw [SimpleGraph.degree, Finset.card_eq_one]
    refine ⟨c', ?_⟩
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -, h2⟩
      rcases TriangulatedDisk.apex_eq hc hd h1 hcd with h | h
      · exact h
      · subst h
        rcases h2 with h2 | h2
        · exact absurd h2 hdR
        · exact absurd h2.symm h1.2.1
    · rintro rfl
      exact ⟨hc, Or.inr rfl, Or.inl (Reach.refl hcM)⟩
  have heven : ∀ x, x ≠ b → Even (H.degree x) := by
    intro x hxb
    by_cases hx : Reach T M c' x ∧ T.graph.Adj a x
    · obtain ⟨hx, hax⟩ := hx
      obtain ⟨i, rfl⟩ := hRint x hx
      obtain ⟨y, hy⟩ := TriangulatedDisk.exists_tri_of_adj hax
      obtain ⟨z, hyz, hz⟩ := TriangulatedDisk.exists_second hy
        (by rintro ⟨_, _, h⟩; exact Sum.inr_ne_inl h) (by rintro ⟨_, h, _⟩; exact Sum.inr_ne_inl h)
      have hmem : ∀ y, T.Tri a (Sum.inr i) y → Reach T M c' y ∨ y = b := by
        intro y hy
        rcases hRnb _ hx y hy.rot.adj with h | h | h
        · exact Or.inl h
        · exact absurd h.symm hy.2.2.1
        · exact Or.inr h
      have : H.neighborFinset (Sum.inr i) = {y, z} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, -, -⟩
          exact TriangulatedDisk.apex_eq hy hz h1 hyz
        · rintro (rfl | rfl)
          · exact ⟨hy, Or.inl hx, hmem _ hy⟩
          · exact ⟨hz, Or.inl hx, hmem _ hz⟩
      rw [SimpleGraph.degree, this, Finset.card_pair hyz]
      exact even_two
    · have : H.neighborFinset x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        exact hx ⟨hv.2.1.resolve_right hxb, hv.1.adj⟩
      rw [SimpleGraph.degree, this]
      simp
  have := H.even_card_odd_degree_vertices
  have hs : (Finset.univ.filter fun v => Odd (H.degree v)) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hxb
      exact (Nat.not_odd_iff_even.2 (heven x hxb)) h
    · rintro rfl
      rw [hdb]; exact odd_one
  rw [hs, Finset.card_singleton] at this
  exact absurd this (by decide)

/-- The affine function is not zero at all three vertices of a triangle. -/
theorem no_zero_triangle {a b c' : Fin P.m ⊕ Fin T.n} (hc : T.Tri a b c')
    (ha : drawnAff q w c a = 0) (hb : drawnAff q w c b = 0) (hc0 : drawnAff q w c c' = 0) :
    False := by
  -- otherwise all triangles have value zero
  have key : ∀ x y z, T.Tri x y z → drawnAff q w c x = 0 ∧ drawnAff q w c y = 0 ∧
      drawnAff q w c z = 0 := by
    intro x y z h
    refine TriangulatedDisk.tri_connected (T := T) (S := fun x y z => drawnAff q w c x = 0 ∧
      drawnAff q w c y = 0 ∧ drawnAff q w c z = 0) (fun _ _ _ h => ⟨h.2.1, h.2.2, h.1⟩)
      (fun _ _ _ h => ⟨h.2.1, h.1, h.2.2⟩) ?_ hc ⟨ha, hb, hc0⟩ h
    rintro x y z d h1 ⟨hx, hy, hz⟩ h2 - -
    refine ⟨hx, hy, ?_⟩
    rcases lt_trichotomy (drawnAff q w c d) 0 with h | h | h
    · refine (no_zero_triangle_aux hN hn hq (w := -w) (c := -c) (neg_ne_zero.2 hw) ?_ h1 h2
        (by rw [drawnAff_neg, hx, neg_zero]) (by rw [drawnAff_neg, hy, neg_zero])
        (by rw [drawnAff_neg, hz, neg_zero]) (by rw [drawnAff_neg]; linarith)).elim
      obtain ⟨o, h1, h2⟩ := ho
      refine ⟨o, h1, ?_⟩
      simp only [aff, inner_neg_left] at h2 ⊢
      linarith
    · exact h
    · exact (no_zero_triangle_aux hN hn hq hw ho h1 h2 hx hy hz h).elim
  have hb : ∀ b : Fin P.m, aff w c (P.p b) = 0 := by
    intro b
    obtain ⟨x, hx⟩ := TriangulatedDisk.exists_tri_of_adj (adj_next (T := T) b)
    exact (key _ _ _ hx).1
  obtain ⟨i, j, l, h⟩ := P.not_collinear
  exact hw (aff_eq_zero_of_three h (hb i) (hb j) (hb l)).1

/-- The affine function has opposite signs at the two apexes of an edge where it is zero. -/
theorem opposite_signs {a b c' d : Fin P.m ⊕ Fin T.n} (hc : T.Tri a b c') (hd : T.Tri a b d)
    (hcd : c' ≠ d) (ha : drawnAff q w c a = 0) (hb : drawnAff q w c b = 0) :
    drawnAff q w c c' * drawnAff q w c d < 0 := by
  have aux : ∀ (w : Plane) (c : ℝ), w ≠ 0 → (∃ o ∈ interior P.carrier, aff w c o = 0) →
      drawnAff q w c a = 0 → drawnAff q w c b = 0 → 0 < drawnAff q w c c' →
      ¬ 0 < drawnAff q w c d := by
    intro w c hw ho ha hb hcpos hdpos
    obtain ⟨r, hr⟩ := reach_boundary hN hn hq hcpos
    refine not_escape hN hn hq hw ho hc hd hcd ha hb hdpos r (hr.mono fun v hv => ?_)
    have hv : 0 < drawnAff q w c v := hv
    refine ⟨not_lt.2 hv.le, ?_, ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have h1 : drawnAff q w c c' ≠ 0 := fun h => no_zero_triangle hN hn hq hw ho hc ha hb h
  have h2 : drawnAff q w c d ≠ 0 := fun h => no_zero_triangle hN hn hq hw ho hd ha hb h
  by_contra h
  push Not at h
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · have h4 : drawnAff q w c d < 0 := by
      by_contra h4
      have : 0 < drawnAff q w c d := lt_of_le_of_ne (not_lt.1 h4) (Ne.symm h2)
      nlinarith
    refine aux (-w) (-c) (neg_ne_zero.2 hw) ?_ (by rw [drawnAff_neg, ha, neg_zero])
      (by rw [drawnAff_neg, hb, neg_zero]) (by rw [drawnAff_neg]; linarith)
      (by rw [drawnAff_neg]; linarith)
    obtain ⟨o, h1, h2⟩ := ho
    refine ⟨o, h1, ?_⟩
    simp only [aff, inner_neg_left] at h2 ⊢
    linarith
  · refine aux w c hw ho ha hb h3 (lt_of_le_of_ne ?_ (Ne.symm h2))
    by_contra h4
    push Not at h4
    nlinarith

end

/-! ### The drawn triangles -/

section

variable (hN : NoDividingEdge T) (hn : 0 < T.n) {q : Weights T} (hq : IsWalk q)
include hN hn hq

theorem drawn_nondegenerate {a b c : Fin P.m ⊕ Fin T.n} (h : T.Tri a b c) :
    signedArea (vertexPosition T (harmonicPos q) a) (vertexPosition T (harmonicPos q) b)
      (vertexPosition T (harmonicPos q) c) ≠ 0 := by
  intro h0
  set f := vertexPosition T (harmonicPos q) with hf
  -- an affine function that vanishes at the three points
  obtain ⟨w, d, hw, ha, hb, hc⟩ : ∃ (w : Plane) (d : ℝ), w ≠ 0 ∧ aff w d (f a) = 0 ∧
      aff w d (f b) = 0 ∧ aff w d (f c) = 0 := by
    by_cases hab : f a = f b
    · by_cases hac : f a = f c
      · refine ⟨!₂[1, 0], inner ℝ !₂[1, 0] (f a), fun h => ?_, by simp [aff], ?_, ?_⟩
        · have := congrArg (fun v : Plane => v 0) h
          simp at this
        · rw [← hab]; simp [aff]
        · rw [← hac]; simp [aff]
      · refine ⟨_, inner ℝ (areaNormal (f a) (f c)) (f a), areaNormal_ne hac, ?_, ?_, ?_⟩
        · rw [← signedArea_eq_aff]; simp
        · rw [← signedArea_eq_aff, ← hab]; simp
        · rw [← signedArea_eq_aff]; simp
    · refine ⟨_, inner ℝ (areaNormal (f a) (f b)) (f a), areaNormal_ne hab, ?_, ?_, ?_⟩
      · rw [← signedArea_eq_aff]; simp
      · rw [← signedArea_eq_aff]; simp
      · rw [← signedArea_eq_aff]; exact h0
  have ho : ∃ o ∈ interior P.carrier, aff w d o = 0 := by
    rcases a with a | i
    · rcases b with b | i
      · rcases c with c | i
        · exact absurd h (TriangulatedDisk.exists_interior hN hn)
        · exact ⟨_, harmonicPos_mem hN hn hq i, hc⟩
      · exact ⟨_, harmonicPos_mem hN hn hq i, hb⟩
    · exact ⟨_, harmonicPos_mem hN hn hq i, ha⟩
  exact no_zero_triangle hN hn hq hw ho h ha hb hc

theorem drawn_opposite {a b c d : Fin P.m ⊕ Fin T.n} (hc : T.Tri a b c) (hd : T.Tri a b d)
    (hcd : c ≠ d) :
    signedArea (vertexPosition T (harmonicPos q) a) (vertexPosition T (harmonicPos q) b)
      (vertexPosition T (harmonicPos q) c) *
    signedArea (vertexPosition T (harmonicPos q) a) (vertexPosition T (harmonicPos q) b)
      (vertexPosition T (harmonicPos q) d) < 0 := by
  set f := vertexPosition T (harmonicPos q) with hf
  have hab : f a ≠ f b := by
    intro h
    apply drawn_nondegenerate hN hn hq hc
    rw [← hf, h]; simp only [signedArea]; ring
  have h1 : ¬ Bd P T.n a b := fun h => hcd (TriangulatedDisk.apex_unique h hc hd)
  have h2 : ¬ Bd P T.n b a := fun h => hcd (TriangulatedDisk.apex_unique h hc.swap hd.swap)
  have z1 : aff (areaNormal (f a) (f b)) (inner ℝ (areaNormal (f a) (f b)) (f a)) (f a) = 0 := by
    rw [← signedArea_eq_aff]; simp
  have z2 : aff (areaNormal (f a) (f b)) (inner ℝ (areaNormal (f a) (f b)) (f a)) (f b) = 0 := by
    rw [← signedArea_eq_aff]; simp
  rw [signedArea_eq_aff, signedArea_eq_aff]
  refine opposite_signs hN hn hq (areaNormal_ne hab) ?_ hc hd hcd z1 z2
  rcases TriangulatedDisk.interior_of_not_bd hN hn hc.adj h1 h2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, harmonicPos_mem hN hn hq i, z1⟩
  · exact ⟨_, harmonicPos_mem hN hn hq i, z2⟩

theorem drawn_boundary {b : Fin P.m} {c : Fin P.m ⊕ Fin T.n}
    (h : T.Tri (Sum.inl b) (Sum.inl (P.next b)) c) :
    0 < signedArea (P.p b) (P.p (P.next b)) (vertexPosition T (harmonicPos q) c) := by
  rcases c with c | i
  · exact absurd h (TriangulatedDisk.exists_interior hN hn)
  · exact P.area_next_pos b (harmonicPos_mem hN hn hq i)

end

end LinearConstraintsConnectedFibresAllDrawings
