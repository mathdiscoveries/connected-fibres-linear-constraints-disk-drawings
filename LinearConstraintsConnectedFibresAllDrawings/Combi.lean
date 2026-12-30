/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Pages
public import LinearConstraintsConnectedFibresAllDrawings.Polygon
public import Mathlib.Analysis.Complex.Isometry

/-!
# Combinatorial facts about triangulated disks

The incidences of a triangulation with prescribed boundary, the separation property of an edge, and
the consequences of having no dividing edge and at least one interior vertex.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

variable {P : MarkedConvexPolygon}

/-- `a` and `b` are consecutive boundary vertices, in this order. -/
def Bd (P : MarkedConvexPolygon) (n : ℕ) (a b : Fin P.m ⊕ Fin n) : Prop :=
  ∃ q, a = Sum.inl q ∧ b = Sum.inl (P.next q)

namespace TriangulatedDisk

variable (T : TriangulatedDisk P)

/-- The homeomorphism of the definition gives a chart onto the unit disk of `ℂ`. -/
theorem exists_chart : Nonempty (DiskChart T.complex (Bd P T.n)) := by
  classical
  obtain ⟨h, hh⟩ := T.isDisk
  let e : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let ζ : (Fin P.m ⊕ Fin T.n → ℝ) → ℂ := fun t =>
    if ht : t ∈ underlyingSpace T.complex then e (h ⟨t, ht⟩) else 0
  let ρ : ℂ → Fin P.m ⊕ Fin T.n → ℝ := fun z =>
    if hz : ‖e.symm z‖ ≤ 1 then (h.symm ⟨e.symm z, by simpa using hz⟩ : _) else 0
  have hζ : ∀ t (ht : t ∈ underlyingSpace T.complex), ζ t = e (h ⟨t, ht⟩) := fun t ht => by
    simp only [ζ, ht, dite_true]
  have hρ : ∀ z (hz : ‖z‖ ≤ 1), ρ z = (h.symm ⟨e.symm z, by simpa using hz⟩ : _) := fun z hz => by
    simp only [ρ]; rw [dite_eq_left (by rw [e.symm.norm_map]; exact hz)]
  have hn : ∀ t (ht : t ∈ underlyingSpace T.complex), ‖ζ t‖ ≤ 1 := fun t ht => by
    rw [hζ t ht, e.norm_map]; exact mem_closedBall_zero_iff.1 (h ⟨t, ht⟩).2
  refine ⟨{ ζ := ζ, ρ := ρ, cont := ?_, cont_inv := ?_, norm_le := hn, inv_mem := ?_,
            left_inv := ?_, right_inv := ?_, bd_ne := ?_, bd_face := ?_, norm_eq := ?_ }⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun t : ↥(underlyingSpace T.complex) => e (h t) := by fun_prop
    convert this using 1
    funext t
    exact hζ t t.2
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : ↥(Metric.closedBall (0 : ℂ) 1) =>
        ((h.symm ⟨e.symm z, mem_closedBall_zero_iff.2 (by
          rw [e.symm.norm_map]; exact mem_closedBall_zero_iff.1 z.2)⟩ : _) :
        Fin P.m ⊕ Fin T.n → ℝ) := by fun_prop
    convert this using 1
    funext z
    exact hρ z (mem_closedBall_zero_iff.1 z.2)
  · intro z hz
    rw [hρ z hz]; exact (h.symm _).2
  · intro t ht
    rw [hρ _ (hn t ht)]
    simp only [hζ t ht, LinearIsometryEquiv.symm_apply_apply, Subtype.coe_eta,
      Homeomorph.symm_apply_apply]
  · intro z hz
    rw [hζ _ (by rw [hρ z hz]; exact (h.symm _).2)]
    simp only [hρ z hz, Subtype.coe_eta, Homeomorph.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  · rintro a b ⟨q, rfl, rfl⟩ h
    exact P.next_ne q (Sum.inl_injective h).symm
  · rintro a b ⟨q, rfl, rfl⟩
    exact T.boundary_edge q
  · intro t ht
    rw [hζ t ht, e.norm_map, hh]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨_, _, ⟨q, rfl, rfl⟩, ht.1, ht.2.1, fun v hv => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hq v hv.1 hv.2
    · rintro ⟨a, b, ⟨q, rfl, rfl⟩, hq⟩
      exact ⟨q, fun v h1 h2 => hq.2.2 v (by simp [h1, h2])⟩

/-- `a, b, c` are the three different vertices of a triangle of `T`. -/
def Tri (a b c : Fin P.m ⊕ Fin T.n) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ {a, b, c} ∈ T.complex.faces

/-- The graph of the edges of `T`. -/
abbrev graph : SimpleGraph (Fin P.m ⊕ Fin T.n) := edgeGraph T.complex

variable {T}

theorem Tri.rot {a b c : Fin P.m ⊕ Fin T.n} (h : T.Tri a b c) : T.Tri b c a := by
  refine ⟨h.2.1, h.2.2.1.symm, h.1.symm, ?_⟩
  have : ({b, c, a} : Finset (Fin P.m ⊕ Fin T.n)) = {a, b, c} := by ext x; simp; tauto
  rw [this]; exact h.2.2.2

theorem Tri.swap {a b c : Fin P.m ⊕ Fin T.n} (h : T.Tri a b c) : T.Tri b a c := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  have : ({b, a, c} : Finset (Fin P.m ⊕ Fin T.n)) = {a, b, c} := by ext x; simp; tauto
  rw [this]; exact h.2.2.2

theorem Tri.card {a b c : Fin P.m ⊕ Fin T.n} (h : T.Tri a b c) :
    ({a, b, c} : Finset (Fin P.m ⊕ Fin T.n)).card = 3 :=
  Finset.card_eq_three.2 ⟨a, b, c, h.1, h.2.2.1, h.2.1, rfl⟩

theorem Tri.adj {a b c : Fin P.m ⊕ Fin T.n} (h : T.Tri a b c) : T.graph.Adj a b :=
  ⟨h.1, face_mono h.2.2.2 (by intro x hx; simp at hx ⊢; tauto) (by simp)⟩

theorem exists_tri {f : Finset (Fin P.m ⊕ Fin T.n)} (hf : f ∈ T.complex.faces) :
    ∃ a b c, T.Tri a b c ∧ f ⊆ {a, b, c} := by
  obtain ⟨Z⟩ := T.exists_chart
  obtain ⟨g, hg, h3, hfg⟩ := Z.exists_triangle hf
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  exact ⟨a, b, c, ⟨hab, hbc, hac, hg⟩, hfg⟩

theorem exists_tri_of_adj {a b : Fin P.m ⊕ Fin T.n} (h : T.graph.Adj a b) : ∃ c, T.Tri a b c := by
  obtain ⟨Z⟩ := T.exists_chart
  obtain ⟨c, h1, h2, h3⟩ := Z.exists_apex h.1 h.2
  exact ⟨c, h.1, h2, h1, h3⟩

theorem exists_second {a b c : Fin P.m ⊕ Fin T.n} (h : T.Tri a b c) (h1 : ¬ Bd P T.n a b)
    (h2 : ¬ Bd P T.n b a) : ∃ d, c ≠ d ∧ T.Tri a b d := by
  obtain ⟨Z⟩ := T.exists_chart
  obtain ⟨d, e1, e2, e3, e4⟩ := Z.exists_second_apex h.1 h1 h2 h.2.2.1 h.2.1 h.2.2.2
  exact ⟨d, e3, h.1, e2, e1, e4⟩

theorem apex_eq {a b c d e : Fin P.m ⊕ Fin T.n} (hc : T.Tri a b c) (hd : T.Tri a b d)
    (he : T.Tri a b e) (hcd : c ≠ d) : e = c ∨ e = d := by
  obtain ⟨Z⟩ := T.exists_chart
  by_contra h
  rw [not_or] at h
  exact Z.page_le_two hc.1 hc.2.2.1 hc.2.1 hd.2.2.1 hd.2.1 he.2.2.1 he.2.1 hcd (Ne.symm h.1)
    (Ne.symm h.2) hc.2.2.2 hd.2.2.2 he.2.2.2

theorem apex_unique {a b c d : Fin P.m ⊕ Fin T.n} (hB : Bd P T.n a b) (hc : T.Tri a b c)
    (hd : T.Tri a b d) : c = d := by
  obtain ⟨Z⟩ := T.exists_chart
  exact Z.page_boundary hB hc.2.2.1 hc.2.1 hd.2.2.1 hd.2.1 hc.2.2.2 hd.2.2.2

/-- A nonempty family of triangles closed under passing through edges off the boundary is
everything. -/
theorem tri_connected {S : Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Prop}
    (hrot : ∀ a b c, S a b c → S b c a) (hswap : ∀ a b c, S a b c → S b a c)
    (hS : ∀ a b c d, T.Tri a b c → S a b c → T.Tri a b d → ¬ Bd P T.n a b → ¬ Bd P T.n b a →
      S a b d)
    {a₀ b₀ c₀ : Fin P.m ⊕ Fin T.n} (h₀ : T.Tri a₀ b₀ c₀) (hS₀ : S a₀ b₀ c₀)
    {a b c : Fin P.m ⊕ Fin T.n} (h : T.Tri a b c) : S a b c := by
  obtain ⟨Z⟩ := T.exists_chart
  -- `S` depends only on the set of vertices
  have hset : ∀ a b c x y z, T.Tri x y z → ({x, y, z} : Finset (Fin P.m ⊕ Fin T.n)) = {a, b, c} →
      S a b c → S x y z := by
    intro a b c x y z ht he hs
    have hx : x ∈ ({a, b, c} : Finset _) := by rw [← he]; simp
    have hy : y ∈ ({a, b, c} : Finset _) := by rw [← he]; simp
    have hz : z ∈ ({a, b, c} : Finset _) := by rw [← he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    obtain ⟨n1, n2, n3, -⟩ := ht
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> first
        | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd rfl n3
        | exact hs | exact hrot _ _ _ hs | exact hrot _ _ _ (hrot _ _ _ hs)
        | exact hswap _ _ _ hs | exact hswap _ _ _ (hrot _ _ _ hs)
        | exact hswap _ _ _ (hrot _ _ _ (hrot _ _ _ hs))
  have := Z.triangles_connected
    (S := {f | ∀ x y z, T.Tri x y z → ({x, y, z} : Finset _) = f → S x y z})
    (f₀ := {a₀, b₀, c₀}) (fun x y z ht he => hset _ _ _ _ _ _ ht he hS₀) h₀.2.2.2 h₀.card ?_
    h.2.2.2 h.card
  · exact this a b c h rfl
  · intro f hf hfK h3 g hgK hg3 a b hab haf hbf hag hbg h1 h2 x y z ht he
    have third : ∀ f ∈ T.complex.faces, f.card = 3 → a ∈ f → b ∈ f →
        ∃ c, T.Tri a b c ∧ f = {a, b, c} := by
      intro f hfK h3 haf hbf
      obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({a, b} : Finset (Fin P.m ⊕ Fin T.n))) (t := f)
        (by rw [Finset.card_pair hab, h3]; norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
      have hc3 : ({a, b, c} : Finset (Fin P.m ⊕ Fin T.n)).card = 3 :=
        Finset.card_eq_three.2 ⟨a, b, c, hab, Ne.symm hc'.1, Ne.symm hc'.2, rfl⟩
      have he : ({a, b, c} : Finset (Fin P.m ⊕ Fin T.n)) = f := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc3, h3])
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact ⟨c, ⟨hab, Ne.symm hc'.2, Ne.symm hc'.1, he ▸ hfK⟩, he.symm⟩
    obtain ⟨c, hc, rfl⟩ := third f hfK h3 haf hbf
    obtain ⟨d, hd, rfl⟩ := third g hgK hg3 hag hbg
    exact hset _ _ _ _ _ _ ht he (hS a b c d hc (hf a b c hc rfl) hd h1 h2)

/-- **Separation.** Let `N` be a connected set of vertices that contains a neighbour of each end of
an edge `a b` but neither end. Then the two apexes `c, d` of the edge are not both joined to the
boundary by walks that avoid `N`, `a` and `b`. -/
theorem separation {a b c d : Fin P.m ⊕ Fin T.n} (hc : T.Tri a b c) (hd : T.Tri a b d)
    (hcd : c ≠ d) {N : Set (Fin P.m ⊕ Fin T.n)} (ha : a ∉ N) (hb : b ∉ N)
    {x y : Fin P.m ⊕ Fin T.n} (hx : x ∈ N) (hbx : T.graph.Adj b x) (hy : y ∈ N)
    (hya : T.graph.Adj y a) (w : T.graph.Walk x y) (hw : ∀ z ∈ w.support, z ∈ N)
    {q r : Fin P.m} (wc : T.graph.Walk c (Sum.inl q)) (wd : T.graph.Walk d (Sum.inl r))
    (hwc : ∀ z ∈ wc.support, z ∉ N ∧ z ≠ a ∧ z ≠ b)
    (hwd : ∀ z ∈ wd.support, z ∉ N ∧ z ≠ a ∧ z ≠ b) : False := by
  obtain ⟨Z⟩ := T.exists_chart
  let p : T.graph.Walk b a := .cons hbx (w.append (.cons hya .nil))
  have hsup : ∀ z ∈ p.support, z ∈ N ∨ z = a ∨ z = b := by
    intro z hz
    simp only [p, SimpleGraph.Walk.support_cons, List.mem_cons,
      SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_nil, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | hz | rfl | rfl
    exacts [Or.inr (Or.inr rfl), Or.inl (hw z hz), Or.inl hy, Or.inr (Or.inl rfl)]
  have hedge : s(a, b) ∉ p.edges := by
    intro h
    simp only [p, SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_append,
      List.mem_append, SimpleGraph.Walk.edges_nil, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hc.1 rfl, ha hx]
    · exact ha (hw _ (w.fst_mem_support_of_mem_edges h))
    · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [ha hy, hb hy]
  let Λ : T.graph.Walk a a := .cons hc.adj p
  have hoff : ∀ z, z ∉ N ∧ z ≠ a ∧ z ≠ b → z ∉ Λ.support := by
    rintro z ⟨h1, h2, h3⟩ hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz | hz
    · exact h2 hz
    · rcases hsup z hz with h | h | h
      exacts [h1 h, h2 h, h3 h]
  have esc : ∀ {u v : Fin P.m ⊕ Fin T.n} (w : T.graph.Walk u v) (r : Fin P.m), v = Sum.inl r →
      (∀ z ∈ w.support, z ∉ N ∧ z ≠ a ∧ z ≠ b) → Z.turn (vx u) Λ = 0 := by
    intro u v w
    induction w with
    | nil =>
      rintro r rfl h
      exact Z.turn_boundary Λ ⟨r, rfl, rfl⟩ (hoff _ (h _ (by simp)))
    | cons huv w ih =>
      intro r hr h
      rw [Z.turn_adj Λ huv (hoff _ (h _ (by simp))) (hoff _ (h _ (by simp)))]
      exact ih r hr fun z hz => h z (by simp [hz])
  refine Z.turn_ne hc.adj p hedge hc.2.2.1 hc.2.1 hd.2.2.1 hd.2.1 hcd hc.2.2.2 hd.2.2.2
    (fun h => hoff c (hwc c (by simp)) ?_) (fun h => hoff d (hwd d (by simp)) ?_)
    ((esc wc q rfl hwc).trans (esc wd r rfl hwd).symm)
  · exact List.mem_cons_of_mem _ h
  · exact List.mem_cons_of_mem _ h

/-! ### No dividing edge -/

variable (hN : NoDividingEdge T) (hn : 0 < T.n)
include hN

theorem bd_of_adj {q r : Fin P.m} (h : T.graph.Adj (Sum.inl q) (Sum.inl r)) :
    Bd P T.n (Sum.inl q) (Sum.inl r) ∨ Bd P T.n (Sum.inl r) (Sum.inl q) := by
  rcases hN q r (fun h' => h.1 (congrArg _ h')) h.2 with h | h
  exacts [Or.inl ⟨q, rfl, by rw [h]⟩, Or.inr ⟨r, rfl, by rw [h]⟩]

include hn

/-- Every triangle has an interior vertex. -/
theorem exists_interior {q r s : Fin P.m} :
    ¬ T.Tri (Sum.inl q) (Sum.inl r) (Sum.inl s) := by
  intro h
  -- the all-boundary triangles form a closed family
  let S : Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Prop := fun a b c =>
    (∃ q, a = Sum.inl q) ∧ (∃ q, b = Sum.inl q) ∧ ∃ q, c = Sum.inl q
  obtain ⟨a, b, c, ht, hsub⟩ := exists_tri (T := T) (T.complex.singleton_mem (Sum.inr ⟨0, hn⟩))
  have key := tri_connected (T := T) (S := S) (fun a b c h => ⟨h.2.1, h.2.2, h.1⟩)
    (fun a b c h => ⟨h.2.1, h.1, h.2.2⟩) (by
      rintro a b c d hc ⟨⟨q, rfl⟩, ⟨r, rfl⟩, -⟩ - h1 h2
      exact absurd (bd_of_adj hN hc.adj) (by tauto)) h ⟨⟨q, rfl⟩, ⟨r, rfl⟩, ⟨s, rfl⟩⟩ ht
  obtain ⟨⟨q, rfl⟩, ⟨r, rfl⟩, ⟨s, rfl⟩⟩ := key
  have := hsub (Finset.mem_singleton_self _)
  simp at this

/-- An edge off the boundary has an interior vertex. -/
theorem interior_of_not_bd {a b : Fin P.m ⊕ Fin T.n} (h : T.graph.Adj a b)
    (h1 : ¬ Bd P T.n a b) (h2 : ¬ Bd P T.n b a) :
    (∃ i, a = Sum.inr i) ∨ ∃ i, b = Sum.inr i := by
  rcases a with q | i
  · rcases b with r | i
    · exact absurd (bd_of_adj hN h) (by tauto)
    · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl ⟨i, rfl⟩

theorem boundary_apex (q : Fin P.m) :
    ∃ i, T.Tri (Sum.inl q) (Sum.inl (P.next q)) (Sum.inr i) := by
  obtain ⟨c, hc⟩ := exists_tri_of_adj (T := T) (a := Sum.inl q) (b := Sum.inl (P.next q))
    ⟨fun h => P.next_ne q (Sum.inl_injective h).symm, T.boundary_edge q⟩
  rcases c with r | i
  · exact absurd hc (exists_interior hN hn)
  · exact ⟨i, hc⟩

/-- The interior vertices are connected through interior vertices. -/
theorem interior_connected {S : Set (Fin T.n)} (hS : S.Nonempty)
    (h : ∀ i ∈ S, ∀ j, T.graph.Adj (Sum.inr i) (Sum.inr j) → j ∈ S) (j : Fin T.n) : j ∈ S := by
  obtain ⟨i, hi⟩ := hS
  let R : Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Fin P.m ⊕ Fin T.n → Prop := fun a b c =>
    ∃ i ∈ S, a = Sum.inr i ∨ b = Sum.inr i ∨ c = Sum.inr i
  have htri : ∀ i : Fin T.n, ∃ a b c, T.Tri a b c ∧
      (a = Sum.inr i ∨ b = Sum.inr i ∨ c = Sum.inr i) := by
    intro i
    obtain ⟨a, b, c, ht, hsub⟩ := exists_tri (T := T) (T.complex.singleton_mem (Sum.inr i))
    have := hsub (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact ⟨a, b, c, ht, by tauto⟩
  -- a member of `S` in a triangle makes every interior vertex of it a member
  have hprop : ∀ a b c, T.Tri a b c → R a b c →
      ∀ k, (a = Sum.inr k ∨ b = Sum.inr k ∨ c = Sum.inr k) → k ∈ S := by
    rintro a b c ht ⟨i, hi, hia⟩ k hk
    by_cases hik : i = k
    · exact hik ▸ hi
    refine h i hi k ?_
    have hne : (Sum.inr i : Fin P.m ⊕ Fin T.n) ≠ Sum.inr k := fun h => hik (Sum.inr_injective h)
    refine ⟨hne, face_mono ht.2.2.2 ?_ (by simp)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> tauto
  obtain ⟨a, b, c, ht, hia⟩ := htri i
  obtain ⟨a', b', c', ht', hja⟩ := htri j
  refine hprop _ _ _ ht' (tri_connected (T := T) (S := R) ?_ ?_ ?_ ht ⟨i, hi, hia⟩ ht') j hja
  · rintro a b c ⟨i, hi, h⟩; exact ⟨i, hi, by tauto⟩
  · rintro a b c ⟨i, hi, h⟩; exact ⟨i, hi, by tauto⟩
  · intro a b c d hc hR hd h1 h2
    rcases interior_of_not_bd hN hn hc.adj h1 h2 with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, hprop _ _ _ hc hR k (Or.inl hk), Or.inl hk⟩
    · exact ⟨k, hprop _ _ _ hc hR k (Or.inr (Or.inl hk)), Or.inr (Or.inl hk)⟩

end TriangulatedDisk

end LinearConstraintsConnectedFibresAllDrawings
