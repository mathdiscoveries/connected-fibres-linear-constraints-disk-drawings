/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Embed
public import LinearConstraintsConnectedFibresAllDrawings.Spiral

/-!
# Triangulations made by inserting vertices

A triangulation is described by its counterclockwise triangles on any finite vertex set. The cone
over the boundary is one, and a new vertex can be inserted into any triangle. All drawings of the
old triangulation extend, with the new vertex anywhere in the open drawn triangle.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

variable {P : MarkedConvexPolygon} {V : Type} {β : Fin P.m → V} {Q : V → V → V → Prop}

/-- Incidence conditions on the directed edges of oriented triangles `Q` with the boundary cycle `β`
and no dividing edge. Alone they do not ensure that the triangles form a disk. For a finite vertex
set and a pattern that has a drawing, `Pattern.exists_admissible` gives a triangulated disk. -/
structure Pattern (P : MarkedConvexPolygon) {V : Type} (β : Fin P.m → V) (Q : V → V → V → Prop) :
    Prop where
  inj : Function.Injective β
  rot : ∀ a b c, Q a b c → Q b c a
  unique : ∀ a b c d, Q a b c → Q a b d → c = d
  ne : ∀ a b c, Q a b c → a ≠ b
  rev : ∀ a b c, Q a b c → (∃ d, Q b a d) ∨ ∃ q, a = β q ∧ b = β (P.next q)
  boundary : ∀ q, ∃ c, Q (β q) (β (P.next q)) c
  boundary_rev : ∀ q c, ¬ Q (β (P.next q)) (β q) c
  used : ∀ v, ∃ b c, Q v b c
  nodiv : ∀ q r c, Q (β q) (β r) c → r = P.next q ∨ q = P.next r

/-- The positions `g` draw all triangles with positive area, with the boundary vertices in their
places and all other vertices inside. -/
structure Draws (P : MarkedConvexPolygon) {V : Type} (β : Fin P.m → V) (Q : V → V → V → Prop)
    (g : V → Plane) : Prop where
  bd : ∀ q, g (β q) = P.p q
  area : ∀ a b c, Q a b c → 0 < signedArea (g a) (g b) (g c)
  int : ∀ v, v ∉ range β → g v ∈ interior P.carrier

/-- Two vertices of one triangle. -/
def Joined (Q : V → V → V → Prop) (a b : V) : Prop := (∃ c, Q a b c) ∨ ∃ c, Q b a c

/-- The directed edges of the triangle `p, q, r`. -/
def Edges (p q r a b : V) : Prop := (a = p ∧ b = q) ∨ (a = q ∧ b = r) ∨ (a = r ∧ b = p)

/-- The triangles after a new vertex is inserted into the triangle `p, q, r`. -/
def insertTri (Q : V → V → V → Prop) (p q r : V) : Option V → Option V → Option V → Prop
  | some a, some b, some c => Q a b c ∧ ¬ Edges p q r a b
  | some a, some b, none => Edges p q r a b
  | none, some b, some c => Edges p q r b c
  | some a, none, some c => Edges p q r c a
  | none, none, _ => False
  | none, some _, none => False
  | some _, none, none => False

namespace Pattern

variable (H : Pattern P β Q)
include H

theorem distinct {p q r : V} (h : Q p q r) : p ≠ q ∧ q ≠ r ∧ r ≠ p :=
  ⟨H.ne _ _ _ h, H.ne _ _ _ (H.rot _ _ _ h), H.ne _ _ _ (H.rot _ _ _ (H.rot _ _ _ h))⟩

theorem of_edges {p q r a b : V} (h : Q p q r) (hE : Edges p q r a b) : ∃ c, Q a b c := by
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h⟩
  · exact ⟨_, H.rot _ _ _ h⟩
  · exact ⟨_, H.rot _ _ _ (H.rot _ _ _ h)⟩

theorem edges_rot {p q r a b c : V} (h : Q p q r) (h' : Q a b c) (hE : Edges p q r a b) :
    Edges p q r b c := by
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [H.unique _ _ _ _ h' h]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [H.unique _ _ _ _ h' (H.rot _ _ _ h)]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rw [H.unique _ _ _ _ h' (H.rot _ _ _ (H.rot _ _ _ h))]; exact Or.inl ⟨rfl, rfl⟩

theorem edges_unique {p q r a b c : V} (h : Q p q r) (h1 : Edges p q r a b)
    (h2 : Edges p q r a c) : b = c := by
  obtain ⟨n1, n2, n3⟩ := H.distinct h
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all

theorem edges_unique' {p q r a b c : V} (h : Q p q r) (h1 : Edges p q r b a)
    (h2 : Edges p q r c a) : b = c := by
  obtain ⟨n1, n2, n3⟩ := H.distinct h
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all

theorem edge_after {p q r a b : V} (h : Edges p q r a b) : ∃ c, Edges p q r b c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩

theorem edge_before {p q r a b : V} (h : Edges p q r a b) : ∃ c, Edges p q r c a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem insert_edge {p q r a b : V} (h : ∃ c, Q a b c) :
    ∃ c, insertTri Q p q r (some a) (some b) c := by
  obtain ⟨c, hc⟩ := h
  by_cases hE : Edges p q r a b
  · exact ⟨none, hE⟩
  · exact ⟨some c, hc, hE⟩

theorem of_insert {p q r : V} (h : Q p q r) {a b : V} {c : Option V}
    (hc : insertTri Q p q r (some a) (some b) c) : ∃ c, Q a b c := by
  rcases c with _ | c
  · exact H.of_edges h hc
  · exact ⟨c, hc.1⟩

/-- Inserting a vertex into a triangle keeps the incidence conditions of `Pattern`. -/
theorem insert {p q r : V} (h : Q p q r) :
    Pattern P (fun q => some (β q)) (insertTri Q p q r) where
  inj := fun a b hab => H.inj (Option.some_injective _ hab)
  rot := by
    rintro (_ | a) (_ | b) (_ | c) hQ
    · exact hQ
    · exact hQ
    · exact hQ
    · exact hQ
    · exact hQ
    · exact hQ
    · exact hQ
    · refine ⟨H.rot _ _ _ hQ.1, fun hE => hQ.2 ?_⟩
      exact H.edges_rot h (H.rot _ _ _ (H.rot _ _ _ hQ.1))
        (H.edges_rot h (H.rot _ _ _ hQ.1) hE)
  unique := by
    rintro (_ | a) (_ | b) (_ | c) (_ | d) h1 h2
    · rfl
    · exact h1.elim
    · exact h1.elim
    · exact h1.elim
    · rfl
    · exact h1.elim
    · exact h2.elim
    · exact congrArg some (H.edges_unique h h1 h2)
    · rfl
    · exact h1.elim
    · exact h2.elim
    · exact congrArg some (H.edges_unique' h h1 h2)
    · rfl
    · exact absurd h1 h2.2
    · exact absurd h2 h1.2
    · exact congrArg some (H.unique _ _ _ _ h1.1 h2.1)
  ne := by
    rintro (_ | a) (_ | b) c h1 h2
    · rcases c with _ | c <;> exact h1
    · simp at h2
    · simp at h2
    · obtain ⟨d, hd⟩ := H.of_insert h h1
      exact H.ne _ _ _ hd (Option.some_injective _ h2)
  rev := by
    rintro (_ | a) (_ | b) c h1
    · rcases c with _ | c <;> exact h1.elim
    · rcases c with _ | c
      · exact h1.elim
      · obtain ⟨d, hd⟩ := H.edge_before h1
        exact Or.inl ⟨some d, hd⟩
    · rcases c with _ | c
      · exact h1.elim
      · obtain ⟨d, hd⟩ := H.edge_after h1
        exact Or.inl ⟨some d, hd⟩
    · obtain ⟨d, hd⟩ := H.of_insert h h1
      rcases H.rev _ _ _ hd with h2 | ⟨q, rfl, rfl⟩
      · exact Or.inl (H.insert_edge h2)
      · exact Or.inr ⟨q, rfl, rfl⟩
  boundary := fun q => H.insert_edge (H.boundary q)
  boundary_rev := fun q c hc => by
    obtain ⟨d, hd⟩ := H.of_insert h hc
    exact H.boundary_rev q d hd
  used := by
    rintro (_ | v)
    · exact ⟨some p, some q, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨b, hb⟩ := H.used v
      exact ⟨some b, H.insert_edge hb⟩
  nodiv := fun q r c hc => by
    obtain ⟨d, hd⟩ := H.of_insert h hc
    exact H.nodiv _ _ d hd

theorem insert_joined {p q r a b : V} (h : Joined Q a b) :
    Joined (insertTri Q p q r) (some a) (some b) := by
  rcases h with h | h
  · exact Or.inl (H.insert_edge h)
  · exact Or.inr (H.insert_edge h)

omit H in
theorem insert_new (p q r : V) : insertTri Q p q r (some p) (some q) none ∧
    insertTri Q p q r (some q) (some r) none ∧ insertTri Q p q r (some r) (some p) none :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem mem_carrier {g : V → Plane} (hg : Draws P β Q g) (v : V) : g v ∈ P.carrier := by
  by_cases hv : v ∈ range β
  · obtain ⟨q, rfl⟩ := hv
    rw [hg.bd]; exact P.p_mem q
  · exact interior_subset (hg.int v hv)

theorem inside_interior {g : V → Plane} (hg : Draws P β Q g) {p q r : V} {z : Plane}
    (hz : Inside (g p) (g q) (g r) z) : z ∈ interior P.carrier :=
  mem_interior_of_triangle P.convex (H.mem_carrier hg p) (H.mem_carrier hg q)
    (H.mem_carrier hg r) hz.area hz.1 hz.2.1 hz.2.2

/-- A drawing extends to an inserted vertex at any point of the open triangle. -/
theorem insert_draws {g : V → Plane} (hg : Draws P β Q g) {p q r : V} {z : Plane}
    (hz : Inside (g p) (g q) (g r) z) :
    Draws P (fun q => some (β q)) (insertTri Q p q r) fun v => v.elim z g where
  bd := hg.bd
  area := by
    have key : ∀ a b, Edges p q r a b → 0 < signedArea (g a) (g b) z := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hz.2.2
      · rw [← signedArea_rot]; exact hz.1
      · rw [signedArea_rot, signedArea_rot, signedArea_rot]
        rw [signedArea_rot]; exact hz.2.1
    rintro (_ | a) (_ | b) (_ | c) h
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · change 0 < signedArea z (g b) (g c)
      rw [signedArea_rot]; exact key _ _ h
    · exact h.elim
    · change 0 < signedArea (g a) z (g c)
      rw [← signedArea_rot]; exact key _ _ h
    · exact key _ _ h
    · exact hg.area _ _ _ h.1
  int := by
    rintro (_ | v) hv
    · exact H.inside_interior hg hz
    · exact hg.int v fun ⟨q, hq⟩ => hv ⟨q, congrArg some hq⟩

end Pattern

/-! ### The cone over the boundary -/

/-- The triangles of the cone over the boundary cycle. -/
def coneTri (P : MarkedConvexPolygon) : Option (Fin P.m) → Option (Fin P.m) → Option (Fin P.m) →
    Prop
  | some a, some b, none => b = P.next a
  | none, some b, some c => c = P.next b
  | some a, none, some c => a = P.next c
  | some _, some _, some _ => False
  | none, none, _ => False
  | none, some _, none => False
  | some _, none, none => False

theorem cone_pattern (P : MarkedConvexPolygon) : Pattern P some (coneTri P) where
  inj := Option.some_injective _
  rot := by rintro (_ | a) (_ | b) (_ | c) h <;> exact h
  unique := by
    rintro (_ | a) (_ | b) (_ | c) (_ | d) h1 h2 <;>
      first
      | rfl
      | exact h1.elim
      | exact h2.elim
      | exact congrArg some (h1.trans h2.symm)
      | exact congrArg some (P.next_injective (h1.symm.trans h2))
  ne := by
    rintro (_ | a) (_ | b) (_ | c) h1 h2 <;> first | exact h1.elim | simp at h2 | skip
    obtain rfl := h2
    exact P.next_ne a h1.symm
  rev := by
    rintro (_ | a) (_ | b) (_ | c) h1 <;> first | exact h1.elim | skip
    · exact Or.inl ⟨some (P.prev b), (P.next_prev b).symm⟩
    · exact Or.inl ⟨some (P.next a), rfl⟩
    · exact Or.inr ⟨a, rfl, congrArg some h1⟩
  boundary := fun q => ⟨none, rfl⟩
  boundary_rev := by
    rintro q (_ | c) h
    · exact P.next_next_ne q h.symm
    · exact h
  used := by
    rintro (_ | v)
    · have hm := P.three_le
      exact ⟨some ⟨0, by omega⟩, some _, rfl⟩
    · exact ⟨some (P.next v), none, rfl⟩
  nodiv := by
    rintro q r (_ | c) h
    · exact Or.inl h
    · exact h.elim

theorem cone_draws {a : Plane} (ha : a ∈ interior P.carrier) :
    Draws P some (coneTri P) fun v => v.elim a P.p where
  bd := fun q => rfl
  area := by
    rintro (_ | x) (_ | y) (_ | z) h <;> first | exact h.elim | skip
    · obtain rfl : z = P.next y := h
      change 0 < signedArea a (P.p y) (P.p (P.next y))
      rw [signedArea_rot]; exact P.area_next_pos y ha
    · obtain rfl : x = P.next z := h
      change 0 < signedArea (P.p (P.next z)) a (P.p z)
      rw [← signedArea_rot]; exact P.area_next_pos z ha
    · obtain rfl : y = P.next x := h
      exact P.area_next_pos x ha
  int := by
    rintro (_ | v) hv
    · exact ha
    · exact (hv ⟨v, rfl⟩).elim

/-! ### The triangulation of a pattern -/

/-- The simplicial complex of the triangles `Q`. -/
def patternComplex [DecidableEq V] (Q : V → V → V → Prop) (h : ∀ v, ∃ b c, Q v b c) :
    AbstractSimplicialComplex V where
  faces := {f | f.Nonempty ∧ ∃ a b c, Q a b c ∧ f ⊆ {a, b, c}}
  isRelLowerSet_faces := by
    rintro f ⟨hf, a, b, c, hQ, hs⟩
    exact ⟨hf, fun g hg hgn => ⟨hgn, a, b, c, hQ, hg.trans hs⟩⟩
  singleton_mem := fun v => by
    obtain ⟨b, c, h⟩ := h v
    exact ⟨Finset.singleton_nonempty v, v, b, c, h, by simp⟩

/-- A pattern with a drawing is the pattern of an admissible pair, and all drawings of the pattern
are points of the drawing space. -/
theorem Pattern.exists_admissible [Fintype V] (H : Pattern P β Q) {n k : ℕ}
    (hn : Fintype.card V = P.m + n) {w : Fin k → V} (hw : Function.Injective w)
    (hwβ : ∀ l, w l ∉ range β) {g₀ : V → Plane} (hg₀ : Draws P β Q g₀) :
    ∃ (A : AdmissiblePair P k) (e : V → Fin P.m ⊕ Fin A.T.n), A.T.n = n ∧
      Function.Injective e ∧ (∀ q, e (β q) = Sum.inl q) ∧ (∀ l, e (w l) = Sum.inr (A.v l)) ∧
      (∀ a b, Joined Q a b → {e a, e b} ∈ A.T.complex.faces) ∧
      ∀ g, Draws P β Q g → ∃ x ∈ drawingSpace A.T, ∀ v, vertexPosition A.T x (e v) = g v := by
  classical
  -- names of the vertices
  obtain ⟨e, he⟩ : ∃ e : V ≃ Fin P.m ⊕ Fin n, ∀ q, e (β q) = Sum.inl q := by
    let e₁ : {v // v ∈ range β} ≃ Fin P.m := (Equiv.ofInjective β H.inj).symm
    have hc : Fintype.card {v // ¬ v ∈ range β} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_congr e₁, Fintype.card_fin, hn]; omega
    let e₂ : {v // ¬ v ∈ range β} ≃ Fin n := Fintype.equivFinOfCardEq hc
    refine ⟨(Equiv.sumCompl fun v => v ∈ range β).symm.trans (Equiv.sumCongr e₁ e₂), fun q => ?_⟩
    rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos ⟨q, rfl⟩]
    simp only [Equiv.sumCongr_apply, Sum.map_inl]
    congr 1
    exact (Equiv.ofInjective β H.inj).symm_apply_apply q
  have he' : ∀ q, e.symm (Sum.inl q) = β q := fun q => by rw [← he, e.symm_apply_apply]
  let R : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Prop := fun a b c =>
    Q (e.symm a) (e.symm b) (e.symm c)
  have hR : ∀ v, ∃ b c, R v b c := fun v => by
    obtain ⟨b, c, h⟩ := H.used (e.symm v)
    exact ⟨e b, e c, by simpa [R] using h⟩
  let K := patternComplex R hR
  have orient : ∀ g, Draws P β Q g → OrientedDrawing P K (g ∘ e.symm) R := fun g hg =>
    { rot := fun a b c h => H.rot _ _ _ h
      unique := fun a b c d h h' => e.symm.injective (H.unique _ _ _ _ h h')
      area := fun a b c h => hg.area _ _ _ h
      rev := fun a b c h => by
        rcases H.rev _ _ _ h with ⟨d, hd⟩ | ⟨q, h1, h2⟩
        · exact Or.inl ⟨e d, by simpa [R] using hd⟩
        · refine Or.inr ⟨q, ?_, ?_⟩
          · rw [← he, ← h1, e.apply_symm_apply]
          · rw [← he, ← h2, e.apply_symm_apply]
      boundary := fun q => by
        obtain ⟨c, hc⟩ := H.boundary q
        exact ⟨e c, by simpa [R, he'] using hc⟩
      boundary_rev := fun q c h => H.boundary_rev q (e.symm c) (by simpa only [R, he'] using h)
      face := fun a b c h => ⟨⟨a, by simp⟩, a, b, c, h, subset_rfl⟩
      cover := fun f hf => hf.2
      inl := fun q => by rw [Function.comp_apply, he', hg.bd]
      inr := fun i => hg.int _ fun ⟨q, hq⟩ => by
        have := he q
        rw [hq, e.apply_symm_apply] at this
        exact Sum.inr_ne_inl this }
  have joined : ∀ a b, Joined Q a b → {e a, e b} ∈ K.faces := by
    rintro a b (⟨c, h⟩ | ⟨c, h⟩)
    · exact ⟨⟨e a, by simp⟩, e a, e b, e c, by simpa [R] using h, by
        intro x hx; simp at hx ⊢; tauto⟩
    · exact ⟨⟨e a, by simp⟩, e b, e a, e c, by simpa [R] using h, by
        intro x hx; simp at hx ⊢; tauto⟩
  let T : TriangulatedDisk P :=
    { n := n
      complex := K
      boundary_edge := fun q => by
        have := joined _ _ (Or.inl (H.boundary q)); rwa [he, he] at this
      isDisk := (orient g₀ hg₀).exists_disk }
  have hv : ∀ l, ∃ i : Fin n, e (w l) = Sum.inr i := by
    intro l
    rcases hh : e (w l) with q | i
    · exact absurd ⟨q, by rw [← he', ← hh, e.symm_apply_apply]⟩ (hwβ l)
    · exact ⟨i, rfl⟩
  choose v hv using hv
  have hnd : NoDividingEdge T := by
    rintro q r hqr ⟨-, a, b, c, h, hs⟩
    have hq : Sum.inl q ∈ ({a, b, c} : Finset (Fin P.m ⊕ Fin n)) := hs (by simp)
    have hr : Sum.inl r ∈ ({a, b, c} : Finset (Fin P.m ⊕ Fin n)) := hs (by simp)
    have h : Q (e.symm a) (e.symm b) (e.symm c) := h
    have h2 := H.rot _ _ _ h
    have h3 := H.rot _ _ _ h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq hr
    have key : ∀ q r c, Q (e.symm (Sum.inl q)) (e.symm (Sum.inl r)) c →
        r = P.next q ∨ q = P.next r := fun q r c h => by
      rw [he', he'] at h; exact H.nodiv _ _ _ h
    rcases hq with rfl | rfl | rfl <;> rcases hr with hr | hr | hr <;>
      first
      | exact absurd (Sum.inl_injective hr).symm hqr
      | (subst hr; exact key _ _ _ h)
      | (subst hr; exact key _ _ _ h2)
      | (subst hr; exact key _ _ _ h3)
      | (subst hr; exact (key _ _ _ h).symm)
      | (subst hr; exact (key _ _ _ h2).symm)
      | (subst hr; exact (key _ _ _ h3).symm)
  refine ⟨⟨T, hnd, v, fun l l' hl => hw (e.injective (by rw [hv, hv, hl]))⟩, e, rfl, e.injective,
    he, hv, joined, fun g hg => ?_⟩
  have hpos : ∀ v, vertexPosition T (fun i => g (e.symm (Sum.inr i))) v = g (e.symm v) := by
    rintro (q | i)
    · rw [he', hg.bd]; rfl
    · rfl
  refine ⟨fun i => g (e.symm (Sum.inr i)), mem_drawingSpace_of_oriented (Q := R) ?_, fun v => ?_⟩
  · have : vertexPosition T (fun i => g (e.symm (Sum.inr i))) = g ∘ e.symm := funext hpos
    rw [this]; exact orient g hg
  · have := hpos (e v)
    rwa [e.symm_apply_apply] at this

end LinearConstraintsConnectedFibresAllDrawings
