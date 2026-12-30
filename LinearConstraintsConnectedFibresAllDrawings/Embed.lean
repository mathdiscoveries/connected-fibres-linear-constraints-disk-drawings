/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Signs
public import LinearConstraintsConnectedFibresAllDrawings.Geo
public import LinearConstraintsConnectedFibresAllDrawings.Tilt

/-!
# Harmonic drawings are drawings, and every drawing is harmonic

Let the triangulated disk have no dividing edge and at least one interior vertex. The harmonic
positions of any walk with positive weights give a drawing in the drawing space, and there is a
continuous choice of such weights for every drawing. This gives explicit paths in the drawing space.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

variable {P : MarkedConvexPolygon} {T : TriangulatedDisk P}

theorem drawingMap_eq (x : Fin T.n → Plane) (t : ↥(underlyingSpace T.complex)) :
    drawingMap T x t = plMap (vertexPosition T x) t := rfl

/-- An oriented family of drawn triangles gives a drawing. -/
theorem mem_drawingSpace_of_oriented {x : Fin T.n → Plane}
    {Q : Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Prop}
    (D : OrientedDrawing P T.complex (vertexPosition T x) Q) : x ∈ drawingSpace T :=
  ⟨fun i => D.inr i, D.exists_homeo⟩

section

variable (hN : NoDividingEdge T) (hn : 0 < T.n)
include hN hn

/-- The positively oriented triangles of a harmonic drawing. -/
theorem harmonic_oriented {q : Weights T} (hq : IsWalk q) :
    OrientedDrawing P T.complex (vertexPosition T (harmonicPos q)) fun a b c =>
      T.Tri a b c ∧ 0 < signedArea (vertexPosition T (harmonicPos q) a)
        (vertexPosition T (harmonicPos q) b) (vertexPosition T (harmonicPos q) c) := by
  have hbd : ∀ b c, T.Tri (Sum.inl b) (Sum.inl (P.next b)) c →
      0 < signedArea (vertexPosition T (harmonicPos q) (Sum.inl b))
        (vertexPosition T (harmonicPos q) (Sum.inl (P.next b)))
        (vertexPosition T (harmonicPos q) c) := fun b c h => drawn_boundary hN hn hq h
  refine ⟨?_, ?_, fun _ _ _ h => h.2, ?_, ?_, ?_, fun _ _ _ h => h.1.2.2.2, ?_, fun _ => rfl, ?_⟩
  · rintro a b c ⟨h1, h2⟩
    exact ⟨h1.rot, by rw [← signedArea_rot]; exact h2⟩
  · rintro a b c d ⟨h1, h2⟩ ⟨h3, h4⟩
    by_contra hcd
    have := drawn_opposite hN hn hq h1 h3 hcd
    have := mul_pos h2 h4
    linarith
  · rintro a b c ⟨h1, h2⟩
    by_cases hab : Bd P T.n a b
    · exact Or.inr hab
    by_cases hba : Bd P T.n b a
    · obtain ⟨r, rfl, rfl⟩ := hba
      have := hbd r c h1.swap
      rw [signedArea_swap] at this
      linarith
    · left
      obtain ⟨d, hcd, hd⟩ := TriangulatedDisk.exists_second h1 hab hba
      refine ⟨d, hd.swap, ?_⟩
      have := drawn_opposite hN hn hq h1 hd hcd
      rw [signedArea_swap]
      by_contra h
      push Not at h
      nlinarith
  · intro r
    obtain ⟨i, hi⟩ := TriangulatedDisk.boundary_apex hN hn r
    exact ⟨_, hi, hbd r _ hi⟩
  · rintro r c ⟨h1, h2⟩
    have := hbd r c h1.swap
    rw [signedArea_swap] at this
    linarith
  · intro g hg
    obtain ⟨a, b, c, h, hsub⟩ := TriangulatedDisk.exists_tri hg
    rcases lt_or_gt_of_ne (drawn_nondegenerate hN hn hq h) with h' | h'
    · refine ⟨b, a, c, ⟨h.swap, by rw [signedArea_swap]; linarith⟩, fun x hx => ?_⟩
      have := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
    · exact ⟨a, b, c, ⟨h, h'⟩, hsub⟩
  · exact fun i => harmonicPos_mem hN hn hq i

/-- **The embedding theorem.** Harmonic positions form a drawing. -/
theorem harmonicPos_mem_drawingSpace {q : Weights T} (hq : IsWalk q) :
    harmonicPos q ∈ drawingSpace T :=
  mem_drawingSpace_of_oriented (harmonic_oriented hN hn hq)

end

/-- In a drawing every open half-plane at an interior vertex contains a neighbour. -/
theorem exists_neighbour {x : Fin T.n → Plane} (hx : x ∈ drawingSpace T) (i : Fin T.n) {w : Plane}
    (hw : w ≠ 0) : ∃ v, T.graph.Adj (Sum.inr i) v ∧ 0 < inner ℝ w (vertexPosition T x v - x i) := by
  obtain ⟨hint, h, hh⟩ := hx
  have hv : vx (Sum.inr i) ∈ underlyingSpace T.complex :=
    cell_subset (T.complex.singleton_mem (Sum.inr i)) (vx_mem (by simp))
  let t₀ : ↥(underlyingSpace T.complex) := ⟨vx (Sum.inr i), hv⟩
  have hplus : ∀ t : ↥(underlyingSpace T.complex), (h t : Plane) =
      ∑ v, t.val v • vertexPosition T x v := hh
  have ht₀ : (h t₀ : Plane) = x i := by
    rw [hplus, Finset.sum_eq_single (Sum.inr i) (fun v _ hv => by simp [t₀, vx, hv]) (by simp)]
    simp [t₀, vx, vertexPosition]
  -- points near `x i` come from points with a positive coordinate at `i`
  have hev : ∀ᶠ p : ↥P.carrier in 𝓝 (h t₀), 0 < (h.symm p).val (Sum.inr i) := by
    have hc : Continuous fun p : ↥P.carrier => (h.symm p).val (Sum.inr i) :=
      (continuous_apply (Sum.inr i)).comp (continuous_subtype_val.comp h.symm.continuous)
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < (h.symm (h t₀)).val (Sum.inr i)
    rw [h.symm_apply_apply]
    simp [t₀, vx]
  rw [nhds_subtype_eq_comap, Filter.eventually_comap, ht₀] at hev
  have hc : Continuous fun ε : ℝ => x i + ε • w := by fun_prop
  have h0 : Filter.Tendsto (fun ε : ℝ => x i + ε • w) (𝓝 0) (𝓝 (x i)) := by
    have := hc.tendsto 0
    simpa using this
  have h1 := h0.eventually (hev.and (isOpen_interior.mem_nhds (hint i)))
  obtain ⟨ε, ⟨h2, h3⟩, h4⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have h4 : 0 < ε := h4
  have h5 := h2 ⟨x i + ε • w, interior_subset h3⟩ rfl
  set t := h.symm ⟨x i + ε • w, interior_subset h3⟩ with ht
  have h6 : ∑ v, t.val v • vertexPosition T x v = x i + ε • w := by
    rw [← hplus, ht, h.apply_symm_apply]
  have h7 : ∑ v, t.val v * inner ℝ w (vertexPosition T x v - x i) = ε * ‖w‖ ^ 2 := by
    have : ∑ v, t.val v • (vertexPosition T x v - x i) = ε • w := by
      simp only [smul_sub, Finset.sum_sub_distrib, h6, ← Finset.sum_smul, t.2.2.1, one_smul]
      abel
    have := congrArg (fun p => inner ℝ w p) this
    simpa only [inner_sum, inner_smul_right, real_inner_self_eq_norm_sq] using this
  obtain ⟨v, -, hv⟩ : ∃ v ∈ Finset.univ, 0 < t.val v * inner ℝ w (vertexPosition T x v - x i) := by
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos hno
    rw [h7] at this
    have := mul_pos h4 (pow_pos (norm_pos_iff.2 hw) 2)
    linarith
  have htv : 0 < t.val v := by
    refine lt_of_le_of_ne (t.2.1 v) fun h0 => ?_
    rw [← h0, zero_mul] at hv
    exact lt_irrefl _ hv
  have hpos : 0 < inner ℝ w (vertexPosition T x v - x i) := (mul_pos_iff_of_pos_left htv).1 hv
  refine ⟨v, ⟨?_, ?_⟩, hpos⟩
  · rintro rfl
    simp [vertexPosition] at hpos
  · obtain ⟨f, hf, htf⟩ := mem_underlyingSpace_iff.1 t.2
    refine face_mono hf (fun u hu => ?_) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    by_contra hu'
    rcases hu with rfl | rfl
    · exact h5.ne' (htf.2.2 _ hu')
    · exact htv.ne' (htf.2.2 _ hu')

/-- A continuous choice of weights for all drawings. -/
theorem exists_weights (hN : NoDividingEdge T) (hn : 0 < T.n) :
    ∃ q : ↥(drawingSpace T) → Weights T, Continuous q ∧ (∀ x, IsWalk (q x)) ∧
      ∀ x, harmonicPos (q x) = x.val := by
  classical
  have key : ∀ i : Fin T.n, ∃ r : ↥(drawingSpace T) → Fin P.m ⊕ Fin T.n → ℝ, Continuous r ∧
      (∀ x v, T.graph.Adj (Sum.inr i) v → 0 < r x v) ∧
      (∀ x v, ¬ T.graph.Adj (Sum.inr i) v → r x v = 0) ∧ (∀ x, ∑ v, r x v = 1) ∧
      ∀ x, x.val i = ∑ v, r x v • vertexPosition T x.val v := by
    intro i
    let N := {v // T.graph.Adj (Sum.inr i) v}
    by_cases hD : Nonempty ↥(drawingSpace T)
    swap
    · rw [not_nonempty_iff] at hD
      exact ⟨fun _ _ => 0, continuous_const, fun x => hD.elim x, fun x => hD.elim x,
        fun x => hD.elim x, fun x => hD.elim x⟩
    obtain ⟨x₀⟩ := hD
    have : Nonempty N := by
      obtain ⟨v, hv, -⟩ := exists_neighbour x₀.2 i (w := EuclideanSpace.single 0 1) (by simp)
      exact ⟨⟨v, hv⟩⟩
    have hpos : ∀ v, Continuous fun x : ↥(drawingSpace T) => vertexPosition T x.val v := by
      rintro (b | j)
      · exact continuous_const
      · exact (continuous_apply j).comp continuous_subtype_val
    let y : ↥(drawingSpace T) → N → Plane := fun x v => vertexPosition T x.val v - x.val i
    have hy : Continuous y := continuous_pi fun v =>
      (hpos v).sub ((continuous_apply i).comp continuous_subtype_val)
    obtain ⟨r, hr, hr0, hr1, hr2⟩ := exists_weights_zero hy (fun x w hw => by
        obtain ⟨v, hv, h⟩ := exists_neighbour x.2 i hw
        exact ⟨⟨v, hv⟩, h⟩)
    have hsum : ∀ {M : Type} [AddCommMonoid M] (g : Fin P.m ⊕ Fin T.n → M),
        (∀ v, ¬ T.graph.Adj (Sum.inr i) v → g v = 0) → ∑ v, g v = ∑ v : N, g v := by
      intro M _ g hg
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun v =>
        T.graph.Adj (Sum.inr i) v)) fun v _ hv => hg v (by simpa using hv)]
      exact Finset.sum_subtype _ (by simp) _
    let R : ↥(drawingSpace T) → Fin P.m ⊕ Fin T.n → ℝ := fun x v =>
      if hv : T.graph.Adj (Sum.inr i) v then r x ⟨v, hv⟩ else 0
    have hR0 : ∀ x v, ¬ T.graph.Adj (Sum.inr i) v → R x v = 0 := fun x v hv => by simp [R, hv]
    have hR1 : ∀ x (v : N), R x v = r x v := fun x v => by
      simp only [R, v.2, dite_true, Subtype.coe_eta]
    have hRs : ∀ x, ∑ v, R x v = 1 := fun x => by
      rw [hsum _ (hR0 x), ← hr1 x]; exact Finset.sum_congr rfl fun v _ => hR1 x v
    refine ⟨R, continuous_pi fun v => ?_, fun x v hv => ?_, hR0, hRs, fun x => ?_⟩
    · by_cases hv : T.graph.Adj (Sum.inr i) v
      · simp only [R, hv, dite_true]
        exact (continuous_apply (⟨v, hv⟩ : N)).comp hr
      · simp only [R, hv, dite_false]; exact continuous_const
    · rw [hR1 x ⟨v, hv⟩]; exact hr0 x _
    · have h2 : ∑ v, R x v • (vertexPosition T x.val v - x.val i) = 0 := by
        rw [hsum _ fun v hv => by rw [hR0 x v hv, zero_smul], ← hr2 x]
        exact Finset.sum_congr rfl fun v _ => by rw [hR1]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hRs, one_smul,
        sub_eq_zero] at h2
      exact h2.symm
  choose r h1 h2 h3 h4 h5 using key
  have hw : ∀ x, IsWalk (T := T) fun i => r i x := fun x =>
    ⟨fun i v hv => h2 i x v hv, fun i v hv => h3 i x v hv, fun i => h4 i x⟩
  exact ⟨fun x i => r i x, continuous_pi fun i => h1 i, hw,
    fun x => (eq_harmonicPos hN hn (hw x) fun i => h5 i x).symm⟩

/-- Some walk with positive weights exists. -/
theorem exists_isWalk (T : TriangulatedDisk P) (hN : NoDividingEdge T) (hn : 0 < T.n) :
    ∃ q : Weights T, IsWalk q := by
  classical
  let d : Fin T.n → ℝ := fun i => ∑ v, if T.graph.Adj (Sum.inr i) v then (1 : ℝ) else 0
  have hd : ∀ i, 0 < d i := by
    intro i
    obtain ⟨a, b, c, ht, hs⟩ := TriangulatedDisk.exists_tri (T := T)
      (T.complex.singleton_mem (Sum.inr i))
    obtain ⟨v, hv⟩ : ∃ v, T.graph.Adj (Sum.inr i) v := by
      have := hs (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> rw [h]
      exacts [⟨b, ht.adj⟩, ⟨c, ht.rot.adj⟩, ⟨a, ht.rot.rot.adj⟩]
    refine Finset.sum_pos' (fun v _ => by split_ifs <;> norm_num)
      ⟨v, Finset.mem_univ _, by simp [hv]⟩
  refine ⟨fun i v => (if T.graph.Adj (Sum.inr i) v then 1 else 0) / d i, fun i v hv => ?_,
    fun i v hv => by simp [hv], fun i => ?_⟩
  · simp only [hv, ite_true]; exact div_pos one_pos (hd i)
  · rw [← Finset.sum_div, div_self (hd i).ne']

theorem drawingSpace_nonempty (hN : NoDividingEdge T) (hn : 0 < T.n) :
    (drawingSpace T).Nonempty := by
  obtain ⟨q, hq⟩ := exists_isWalk T hN hn
  exact ⟨_, harmonicPos_mem_drawingSpace hN hn hq⟩

end LinearConstraintsConnectedFibresAllDrawings
