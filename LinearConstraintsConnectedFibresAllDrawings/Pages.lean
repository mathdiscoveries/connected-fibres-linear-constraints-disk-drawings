/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Disk
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Edges, closed walks and connectivity in a triangulated disk

An edge off the boundary is in exactly two triangles and a boundary edge in exactly one. A closed
walk that uses an edge off the boundary once and avoids the two apexes of that edge has different
turns seen from these apexes. The triangles are connected through the edges off the boundary.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The part of the cell of `f` where the coordinates `a` and `b` are positive. -/
def page (f : Finset V) (a b : V) : Set (V → ℝ) := cell f ∩ {t | 0 < t a ∧ 0 < t b}

theorem convex_pos (a : V) : Convex ℝ {t : V → ℝ | 0 < t a} :=
  convex_halfSpace_gt (f := fun t : V → ℝ => t a) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

theorem convex_page (f : Finset V) (a b : V) : Convex ℝ (page f a b) :=
  (convex_cell f).inter ((convex_pos a).inter (convex_pos b))

theorem bary_mem_page {f : Finset V} {a b : V} (ha : a ∈ f) (hb : b ∈ f) :
    bary f ∈ page f a b := ⟨bary_mem ⟨a, ha⟩, bary_pos ha, bary_pos hb⟩

/-- A cell with fewer vertices does not contain the barycentre. -/
theorem bary_not_mem {f g : Finset V} (h : ¬ f ⊆ g) : bary f ∉ cell g := by
  obtain ⟨v, hv, hg⟩ := Finset.not_subset.1 h
  exact not_mem_cell (bary_pos hv) hg

/-- The graph of the edges of a complex. -/
def edgeGraph (K : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ {v, w} ∈ K.faces
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace DiskChart

variable {K : AbstractSimplicialComplex V} {Bd : V → V → Prop} (Z : DiskChart K Bd)
include Z

/-- A function that is continuous on a preconnected set and has exponential one there is constant on
this set. -/
theorem const_of_exp {Y : Set (V → ℝ)} (hY : IsPreconnected Y) {g : (V → ℝ) → ℂ}
    (hg : ContinuousOn g Y) (h : ∀ y ∈ Y, Complex.exp (g y) = 1) {x y : V → ℝ} (hx : x ∈ Y)
    (hy : y ∈ Y) : g x = g y := by
  have := log_unique_on hY hg (continuousOn_const (c := (0 : ℂ)))
    (fun z hz => by rw [h z hz, Complex.exp_zero]) hx hy
  simpa using this

theorem pair_mem {a b c : V} (h : {a, b, c} ∈ K.faces) :
    ({a, b} : Finset V) ∈ K.faces ∧ ({b, c} : Finset V) ∈ K.faces ∧
      ({c, a} : Finset V) ∈ K.faces := by
  refine ⟨face_mono h ?_ (by simp), face_mono h ?_ (by simp), face_mono h ?_ (by simp)⟩ <;>
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto

/-- The turn of the loop `a, c, b, d`. -/
def loopTurn (y : V → ℝ) (a b c d : V) : ℂ :=
  Z.inc y a c + Z.inc y c b + Z.inc y b d + Z.inc y d a

theorem loopTurn_const {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hc : {a, b, c} ∈ K.faces) (hd : {a, b, d} ∈ K.faces)
    {f : Finset V} (hf : f ∈ K.faces) {x y : V → ℝ} (hx : x ∈ page f a b) (hy : y ∈ page f a b) :
    Z.loopTurn x a b c d = Z.loopTurn y a b c d := by
  have hsub : page f a b ⊆ underlyingSpace K := fun t ht => cell_subset hf ht.1
  have e1 : ({a, c} : Finset V) ∈ K.faces := by rw [Finset.pair_comm]; exact (Z.pair_mem hc).2.2
  have e2 : ({c, b} : Finset V) ∈ K.faces := by rw [Finset.pair_comm]; exact (Z.pair_mem hc).2.1
  have e3 := (Z.pair_mem hd).2.1
  have e4 := (Z.pair_mem hd).2.2
  have n1 : ∀ t ∈ page f a b, t ∉ cell {a, c} := fun t ht =>
    not_mem_cell ht.2.2 (by simp [hab.symm, hbc])
  have n2 : ∀ t ∈ page f a b, t ∉ cell {c, b} := fun t ht =>
    not_mem_cell ht.2.1 (by simp [hab, hac])
  have n3 : ∀ t ∈ page f a b, t ∉ cell {b, d} := fun t ht =>
    not_mem_cell ht.2.1 (by simp [hab, had])
  have n4 : ∀ t ∈ page f a b, t ∉ cell {d, a} := fun t ht =>
    not_mem_cell ht.2.2 (by simp [hab.symm, hbd])
  refine Z.const_of_exp (convex_page f a b).isPreconnected (g := fun t => Z.loopTurn t a b c d)
    ?_ ?_ hx hy
  · exact (((Z.continuousOn_inc e1 hsub n1).add (Z.continuousOn_inc e2 hsub n2)).add
      (Z.continuousOn_inc e3 hsub n3)).add (Z.continuousOn_inc e4 hsub n4)
  · intro t ht
    have hv : ∀ v ∈ ({a, b, c, d} : Finset V), Z.ζ (vx v) - Z.ζ t ≠ 0 := by
      intro v hv
      refine Z.ζ_ne (cell_subset (K.singleton_mem v) (vx_mem (by simp))) (hsub ht) fun h => ?_
      have h1 : 0 < t a ∧ 0 < t b := ht.2
      rw [← h] at h1
      by_cases hva : a = v
      · rw [vx_ne (show b ≠ v from fun h => hab (hva.trans h.symm))] at h1; exact lt_irrefl _ h1.2
      · rw [vx_ne hva] at h1; exact lt_irrefl _ h1.1
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c (by simp)
    have hd := hv d (by simp)
    simp only [loopTurn, Complex.exp_add]
    rw [Z.exp_inc e1 (hsub ht) (n1 t ht), Z.exp_inc e2 (hsub ht) (n2 t ht),
      Z.exp_inc e3 (hsub ht) (n3 t ht), Z.exp_inc e4 (hsub ht) (n4 t ht)]
    field_simp

theorem loopTurn_eq {a b c d : V} (hc : {a, b, c} ∈ K.faces) (hd : {a, b, d} ∈ K.faces)
    {y : V → ℝ} (hy : y ∈ underlyingSpace K) (hab : y ∉ cell {a, b})
    (hbc : y ∉ cell {b, c}) (hca : y ∉ cell {c, a}) :
    Z.loopTurn y a b c d = Z.triTurn y a b d - Z.triTurn y a b c := by
  have h1 := Z.inc_symm (Z.pair_mem hc).2.1 hy hbc
  have h2 := Z.inc_symm (Z.pair_mem hc).2.2 hy hca
  simp only [loopTurn, triTurn, h1, h2]; ring

theorem not_mem_pairs {a b c : V} {y : V → ℝ} (h : y ∉ cell {a, b, c}) :
    y ∉ cell {a, b} ∧ y ∉ cell {b, c} ∧ y ∉ cell {c, a} := by
  refine ⟨fun h' => h (cell_mono ?_ h'), fun h' => h (cell_mono ?_ h'),
    fun h' => h (cell_mono ?_ h')⟩ <;>
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto

theorem not_mem_pairs_of_pos {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {y : V → ℝ}
    (hp : ∀ v ∈ ({a, b, c} : Finset V), 0 < y v) :
    y ∉ cell {a, b} ∧ y ∉ cell {b, c} ∧ y ∉ cell {c, a} :=
  ⟨not_mem_cell (hp c (by simp)) (by simp [hac.symm, hbc.symm]),
    not_mem_cell (hp a (by simp)) (by simp [hab, hac]),
    not_mem_cell (hp b (by simp)) (by simp [hab.symm, hbc])⟩

/-- Two different triangles over an edge: the loop through their apexes has nonzero turn, seen
from the edge. -/
theorem loopTurn_ne_zero {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hcd : c ≠ d) (hc : {a, b, c} ∈ K.faces) (hd : {a, b, d} ∈ K.faces) :
    Z.loopTurn (bary {a, b}) a b c d ≠ 0 := by
  have hbe : bary {a, b} ∈ page {a, b, c} a b := by
    have := bary_mem_page (f := ({a, b} : Finset V)) (a := a) (b := b) (by simp) (by simp)
    exact ⟨cell_mono (by intro x hx; simp at hx ⊢; tauto) this.1, this.2⟩
  rw [Z.loopTurn_const hab hac hbc had hbd hc hd hc hbe
    (bary_mem_page (f := ({a, b, c} : Finset V)) (by simp) (by simp))]
  have hp : ∀ v ∈ ({a, b, c} : Finset V), 0 < bary {a, b, c} v := fun v hv => bary_pos hv
  have hm : bary {a, b, c} ∈ cell {a, b, c} := bary_mem (by simp)
  have hn := Z.not_mem_pairs_of_pos hab hbc hac hp
  rw [Z.loopTurn_eq hc hd (cell_subset hc hm) hn.1 hn.2.1 hn.2.2,
    Z.triTurn_eq_zero hd (cell_subset hc hm) (not_mem_cell (hp c (by simp))
      (by simp [hac.symm, hbc.symm, hcd])), zero_sub, neg_ne_zero]
  exact Z.triTurn_ne_zero hab hbc hac hc hm hp

/-- There are at most two triangles over an edge. -/
theorem page_le_two {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hae : a ≠ e) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hc : {a, b, c} ∈ K.faces) (hd : {a, b, d} ∈ K.faces) : {a, b, e} ∉ K.faces := by
  intro he
  apply Z.loopTurn_ne_zero hab hac hbc had hbd hcd hc hd
  have hb : bary {a, b} ∈ page {a, b, e} a b := by
    have := bary_mem_page (f := ({a, b} : Finset V)) (a := a) (b := b) (by simp) (by simp)
    exact ⟨cell_mono (by intro x hx; simp at hx ⊢; tauto) this.1, this.2⟩
  rw [Z.loopTurn_const hab hac hbc had hbd hc hd he hb
    (bary_mem_page (f := ({a, b, e} : Finset V)) (by simp) (by simp))]
  have hp : ∀ v ∈ ({a, b, e} : Finset V), 0 < bary {a, b, e} v := fun v hv => bary_pos hv
  have hm : bary {a, b, e} ∈ cell {a, b, e} := bary_mem (by simp)
  have h1 := not_mem_cell (g := {a, b, c}) (hp e (by simp)) (by simp [hae.symm, hbe.symm, hce.symm])
  have h2 := not_mem_cell (g := {a, b, d}) (hp e (by simp)) (by simp [hae.symm, hbe.symm, hde.symm])
  have hn := Z.not_mem_pairs h1
  rw [Z.loopTurn_eq hc hd (cell_subset he hm) hn.1 hn.2.1 hn.2.2,
    Z.triTurn_eq_zero hd (cell_subset he hm) h2, Z.triTurn_eq_zero hc (cell_subset he hm) h1,
    sub_zero]

/-- A boundary edge is in at most one triangle. -/
theorem page_boundary {a b c d : V} (hB : Bd a b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hc : {a, b, c} ∈ K.faces) (hd : {a, b, d} ∈ K.faces) : c = d := by
  by_contra hcd
  have hab := Z.bd_ne a b hB
  apply Z.loopTurn_ne_zero hab hac hbc had hbd hcd hc hd
  have hm : bary ({a, b} : Finset V) ∈ cell {a, b} := bary_mem (by simp)
  have hK := cell_subset (Z.bd_face a b hB) hm
  obtain ⟨g, hg⟩ := Z.exists_log_boundary hK ((Z.norm_eq _ hK).2 ⟨a, b, hB, hm⟩)
  have hpa : 0 < bary ({a, b} : Finset V) a := bary_pos (by simp)
  have hpb : 0 < bary ({a, b} : Finset V) b := bary_pos (by simp)
  have hsub : ∀ u v : V, {u, v} ∈ K.faces → bary ({a, b} : Finset V) ∉ cell {u, v} →
      cell {u, v} ⊆ underlyingSpace K \ {bary {a, b}} := fun u v h h' t ht =>
    ⟨cell_subset h ht, fun h'' => h' (by rw [← show t = _ from h'']; exact ht)⟩
  have e1 : ({a, c} : Finset V) ∈ K.faces := by rw [Finset.pair_comm]; exact (Z.pair_mem hc).2.2
  have e2 : ({c, b} : Finset V) ∈ K.faces := by rw [Finset.pair_comm]; exact (Z.pair_mem hc).2.1
  rw [loopTurn, Z.inc_eq hg (hsub _ _ e1 (not_mem_cell hpb (by simp [hab.symm, hbc]))),
    Z.inc_eq hg (hsub _ _ e2 (not_mem_cell hpa (by simp [hab, hac]))),
    Z.inc_eq hg (hsub _ _ (Z.pair_mem hd).2.1 (not_mem_cell hpa (by simp [hab, had]))),
    Z.inc_eq hg (hsub _ _ (Z.pair_mem hd).2.2 (not_mem_cell hpb (by simp [hab.symm, hbd])))]
  ring

/-- Every edge has an apex. -/
theorem exists_apex {a b : V} (hab : a ≠ b) (h : {a, b} ∈ K.faces) :
    ∃ c, a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ K.faces := by
  obtain ⟨g, hg, hg3, hsub⟩ := Z.exists_triangle h
  obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b} : Finset V)) (t := g) (by rw [Finset.card_pair hab, hg3]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
  refine ⟨c, Ne.symm hc'.1, Ne.symm hc'.2, face_mono hg ?_ (by simp)⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  exacts [hsub (by simp), hsub (by simp), hc]

/-- An edge off the boundary has a second apex. -/
theorem exists_second_apex {a b c : V} (hab : a ≠ b) (hB : ¬ Bd a b) (hB' : ¬ Bd b a)
    (hac : a ≠ c) (hbc : b ≠ c) (hc : {a, b, c} ∈ K.faces) :
    ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ {a, b, d} ∈ K.faces := by
  by_contra hno
  push Not at hno
  have he := (Z.pair_mem hc).1
  have hm : bary ({a, b} : Finset V) ∈ cell {a, b} := bary_mem (by simp)
  have hK := cell_subset he hm
  have hpa : 0 < bary ({a, b} : Finset V) a := bary_pos (by simp)
  have hpb : 0 < bary ({a, b} : Finset V) b := bary_pos (by simp)
  have h1 : ‖Z.ζ (bary {a, b})‖ < 1 := by
    refine lt_of_le_of_ne (Z.norm_le _ hK) fun h1 => ?_
    obtain ⟨u, v, huv, ht⟩ := (Z.norm_eq _ hK).1 h1
    have ha : a ∈ ({u, v} : Finset V) := by by_contra h; exact not_mem_cell hpa h ht
    have hb : b ∈ ({u, v} : Finset V) := by by_contra h; exact not_mem_cell hpb h ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [hab rfl, hB huv, hB' huv, hab rfl]
  have hnh : cell {a, b, c} ∈ 𝓝[underlyingSpace K] (bary {a, b}) := by
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [pos_mem_nhds (f := {a, b}) (fun v hv => bary_pos hv)] with t ht htK
    obtain ⟨g, hg, hfg, htg⟩ := exists_face_of_pos htK ht
    obtain ⟨g', hg', hg3, hsub⟩ := Z.exists_triangle hg
    obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, b} : Finset V)) (t := g') (by rw [Finset.card_pair hab, hg3]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
    have hsub' : ({a, b, d} : Finset V) ⊆ g' := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hsub (hfg (by simp)), hsub (hfg (by simp)), hd]
    have hcard : ({a, b, d} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, d, hab, Ne.symm hd'.1, Ne.symm hd'.2, rfl⟩
    have hg'e : ({a, b, d} : Finset V) = g' :=
      Finset.eq_of_subset_of_card_le hsub' (by rw [hcard, hg3])
    have hdc : d = c := by
      by_contra hdc
      exact hno d (Ne.symm hd'.1) (Ne.symm hd'.2) (Ne.symm hdc) (hg'e ▸ hg')
    rw [← hdc, hg'e]
    exact cell_mono hsub htg
  refine Z.no_log hK h1 hnh (Z.exists_log_star (c := vx c) ?_ ?_ ?_ hK ?_)
  · -- star-shaped about the apex
    rintro t ⟨ht, hty⟩ r s hr hs hrs
    refine ⟨convex_cell _ (vx_mem (by simp)) ht hr hs hrs, fun h => ?_⟩
    have h : r • vx c + s • t = bary {a, b} := h
    have h0 : (bary ({a, b} : Finset V)) c = 0 := hm.2.2 c (by simp [hac.symm, hbc.symm])
    have h2 := congrFun h c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vx_self, h0] at h2
    have h3 := mul_nonneg hs (ht.1 c)
    have hr0 : r = 0 := by linarith
    have hs1 : s = 1 := by linarith
    rw [hr0, hs1, zero_smul, zero_add, one_smul] at h
    exact hty h
  · refine ⟨vx_mem (by simp), fun h => ?_⟩
    have := congrFun (show vx c = bary {a, b} from h) a
    rw [vx_ne hac] at this
    exact hpa.ne this
  · exact fun t ht => cell_subset hc ht.1
  · exact fun h => h.2 rfl

/-! ### Closed walks -/

/-- The turn of a walk, seen from `y`. -/
def turn (y : V → ℝ) : ∀ {u v : V}, (edgeGraph K).Walk u v → ℂ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ p => Z.inc y u v + turn y p

omit Z in
/-- `y` is on no edge of the walk. -/
def OffWalk (y : V → ℝ) {u v : V} (p : (edgeGraph K).Walk u v) : Prop :=
  ∀ a b, s(a, b) ∈ p.edges → y ∉ cell {a, b}

omit Z in
theorem offWalk_cons {y : V → ℝ} {u v w : V} {h : (edgeGraph K).Adj u v}
    {p : (edgeGraph K).Walk v w} :
    OffWalk y (.cons h p) ↔ y ∉ cell {u, v} ∧ OffWalk y p := by
  constructor
  · exact fun H => ⟨H u v (by simp), fun a b hab => H a b (by simp [hab])⟩
  · rintro ⟨h1, h2⟩ a b hab
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hab
    rcases hab with hab | hab
    · rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · rwa [Finset.pair_comm]
    · exact h2 a b hab

theorem vertex_ne {y : V → ℝ} {a b : V} (h : y ∉ cell {a, b}) : vx a ≠ y ∧ vx b ≠ y :=
  ⟨fun h' => h (h' ▸ vx_mem (by simp)), fun h' => h (h' ▸ vx_mem (by simp))⟩

theorem vx_mem_space (v : V) : vx v ∈ underlyingSpace K :=
  cell_subset (K.singleton_mem v) (vx_mem (by simp))

theorem exp_turn {y : V → ℝ} (hy : y ∈ underlyingSpace K) {u v : V} (p : (edgeGraph K).Walk u v)
    (h : OffWalk y p) (hv : vx v ≠ y) :
    Complex.exp (Z.turn y p) = (Z.ζ (vx v) - Z.ζ y) / (Z.ζ (vx u) - Z.ζ y) := by
  induction p with
  | nil => rw [turn, Complex.exp_zero, div_self (Z.ζ_ne (Z.vx_mem_space _) hy hv)]
  | cons hab p ih =>
    obtain ⟨h1, h2⟩ := offWalk_cons.1 h
    have hn := Z.vertex_ne h1
    rw [turn, Complex.exp_add, ih h2 hv, Z.exp_inc hab.2 hy h1]
    have e1 := Z.ζ_ne (Z.vx_mem_space _) hy hn.1
    have e2 := Z.ζ_ne (Z.vx_mem_space _) hy hn.2
    field_simp

theorem continuousOn_turn {Y : Set (V → ℝ)} (hY : Y ⊆ underlyingSpace K) {u v : V}
    (p : (edgeGraph K).Walk u v) (h : ∀ y ∈ Y, OffWalk y p) :
    ContinuousOn (fun y => Z.turn y p) Y := by
  induction p with
  | nil => exact continuousOn_const
  | cons hab p ih =>
    exact (Z.continuousOn_inc hab.2 hY fun y hy => (offWalk_cons.1 (h y hy)).1).add
      (ih fun y hy => (offWalk_cons.1 (h y hy)).2)

/-- The turn of a closed walk is constant on preconnected sets off the walk. -/
theorem turn_const {Y : Set (V → ℝ)} (hYc : IsPreconnected Y) (hY : Y ⊆ underlyingSpace K)
    {u : V} (p : (edgeGraph K).Walk u u) (h : ∀ y ∈ Y, OffWalk y p) (hu : ∀ y ∈ Y, vx u ≠ y)
    {x y : V → ℝ} (hx : x ∈ Y) (hy : y ∈ Y) : Z.turn x p = Z.turn y p :=
  Z.const_of_exp hYc (Z.continuousOn_turn hY p h) (fun z hz => by
    rw [Z.exp_turn (hY hz) p (h z hz) (hu z hz),
      div_self (Z.ζ_ne (Z.vx_mem_space _) (hY hz) (hu z hz))]) hx hy

theorem mem_support_of_edge {u v : V} (p : (edgeGraph K).Walk u v) {a b : V}
    (h : s(a, b) ∈ p.edges) : a ∈ p.support ∧ b ∈ p.support :=
  ⟨p.fst_mem_support_of_mem_edges h, p.snd_mem_support_of_mem_edges h⟩

/-- The turn of a closed walk is the same seen from two adjacent vertices off the walk. -/
theorem turn_adj {u : V} (p : (edgeGraph K).Walk u u) {v w : V} (hvw : (edgeGraph K).Adj v w)
    (hv : v ∉ p.support) (hw : w ∉ p.support) : Z.turn (vx v) p = Z.turn (vx w) p := by
  have key : ∀ y ∈ cell ({v, w} : Finset V), ∀ g : Finset V, v ∉ g → w ∉ g → y ∉ cell g := by
    intro y hy g h1 h2 hyg
    have : ∀ x, y x = 0 := fun x => by
      by_cases hx : x ∈ g
      · refine hy.2.2 x ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => h1 (h ▸ hx), fun h => h2 (h ▸ hx)⟩
      · exact hyg.2.2 x hx
    have h := hy.2.1
    simp [this] at h
  refine Z.turn_const (convex_cell {v, w}).isPreconnected (cell_subset hvw.2) p ?_ ?_
    (vx_mem (by simp)) (vx_mem (by simp))
  · intro y hy a b hab
    have hs := Z.mem_support_of_edge p hab
    refine key y hy _ ?_ ?_ <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ⟨fun h => hv (h ▸ hs.1), fun h => hv (h ▸ hs.2)⟩
    · exact ⟨fun h => hw (h ▸ hs.1), fun h => hw (h ▸ hs.2)⟩
  · intro y hy h
    refine key y hy {u} ?_ ?_ (h ▸ vx_mem (by simp)) <;> simp only [Finset.mem_singleton]
    · exact fun h => hv (h ▸ p.start_mem_support)
    · exact fun h => hw (h ▸ p.start_mem_support)

/-- The turn of a closed walk is zero, seen from a boundary vertex off the walk. -/
theorem turn_boundary {u : V} (p : (edgeGraph K).Walk u u) {v w : V} (hB : Bd v w)
    (hv : v ∉ p.support) : Z.turn (vx v) p = 0 := by
  obtain ⟨g, hg⟩ := Z.exists_log_boundary (Z.vx_mem_space v)
    ((Z.norm_eq _ (Z.vx_mem_space v)).2 ⟨v, w, hB, vx_mem (by simp)⟩)
  have key : ∀ {a b : V} (q : (edgeGraph K).Walk a b), v ∉ q.support →
      Z.turn (vx v) q = g (vx b) - g (vx a) := by
    intro a b q hq
    induction q with
    | nil => simp [turn]
    | cons hab q ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hq
      rw [turn, ih hq.2, Z.inc_eq hg]
      · ring
      · refine fun t ht => ⟨cell_subset hab.2 ht, fun h => ?_⟩
        have h1 : t v = 1 := by rw [show t = vx v from h, vx_self]
        refine not_mem_cell (by rw [h1]; exact one_pos) ?_ ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hq.1, fun h => hq.2 (h ▸ q.start_mem_support)⟩
  rw [key p hv, sub_self]

/-- The two apexes of an edge see different turns of a closed walk that uses the edge once and
avoids both apexes. -/
theorem turn_ne {a b c d : V} (hadj : (edgeGraph K).Adj a b) (p : (edgeGraph K).Walk b a)
    (hp : s(a, b) ∉ p.edges) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hcd : c ≠ d) (hc : {a, b, c} ∈ K.faces) (hd : {a, b, d} ∈ K.faces)
    (hcp : c ∉ p.support) (hdp : d ∉ p.support) :
    Z.turn (vx c) (.cons hadj p) ≠ Z.turn (vx d) (.cons hadj p) := by
  have hab := hadj.1
  -- each apex sees the same turn as the barycentre of its triangle
  have key : ∀ c, a ≠ c → b ≠ c → {a, b, c} ∈ K.faces → c ∉ p.support →
      Z.turn (vx c) (.cons hadj p) = Z.turn (bary {a, b, c}) (.cons hadj p) := by
    intro c hac hbc hc hcp
    refine Z.turn_const (Y := cell {a, b, c} ∩ {t | 0 < t c})
      ((convex_cell _).inter (convex_pos c)).isPreconnected
      (fun t ht => cell_subset hc ht.1) _ ?_ ?_ ⟨vx_mem (by simp), by simp [vx_self]⟩
      ⟨bary_mem (by simp), bary_pos (by simp)⟩
    · intro y hy
      refine offWalk_cons.2 ⟨not_mem_cell hy.2 (by simp [hac.symm, hbc.symm]), fun u v huv => ?_⟩
      have hs := Z.mem_support_of_edge p huv
      refine not_mem_cell hy.2 ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hcp (h ▸ hs.1), fun h => hcp (h ▸ hs.2)⟩
    · intro y hy h
      have : 0 < y c := hy.2
      rw [← h, vx_ne hac.symm] at this
      exact lt_irrefl _ this
  rw [key c hac hbc hc hcp, key d had hbd hd hdp]
  -- the detour through the apex `c`
  have e1 : (edgeGraph K).Adj a c := ⟨hac, by rw [Finset.pair_comm]; exact (Z.pair_mem hc).2.2⟩
  have e2 : (edgeGraph K).Adj c b :=
    ⟨hbc.symm, by rw [Finset.pair_comm]; exact (Z.pair_mem hc).2.1⟩
  let q : (edgeGraph K).Walk a a := .cons e1 (.cons e2 p)
  have hqoff : ∀ f, ∀ y ∈ page f a b, OffWalk y q := by
    intro f y hy
    refine offWalk_cons.2 ⟨not_mem_cell hy.2.2 (by simp [hab.symm, hbc]), offWalk_cons.2
      ⟨not_mem_cell hy.2.1 (by simp [hab, hac]), fun u v huv => ?_⟩⟩
    by_cases hau : a ∈ ({u, v} : Finset V)
    · by_cases hbu : b ∈ ({u, v} : Finset V)
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hau hbu
        rcases hau with rfl | rfl <;> rcases hbu with rfl | rfl
        exacts [hab rfl, hp huv, hp (by rwa [Sym2.eq_swap]), hab rfl]
      · exact not_mem_cell hy.2.2 hbu
    · exact not_mem_cell hy.2.1 hau
  have hbe : ∀ c, bary {a, b} ∈ page {a, b, c} a b := by
    intro c
    have := bary_mem_page (f := ({a, b} : Finset V)) (a := a) (b := b) (by simp) (by simp)
    exact ⟨cell_mono (by intro x hx; simp at hx ⊢; tauto) this.1, this.2⟩
  have hq : ∀ c, {a, b, c} ∈ K.faces →
      Z.turn (bary {a, b, c}) q = Z.turn (bary {a, b}) q := by
    intro c hc
    refine Z.turn_const (convex_page {a, b, c} a b).isPreconnected
      (fun t ht => cell_subset hc ht.1) q (hqoff _) ?_ (bary_mem_page (by simp) (by simp)) (hbe c)
    intro y hy h
    have : 0 < y b := hy.2.2
    rw [← h, vx_ne hab.symm] at this
    exact lt_irrefl _ this
  have hrel : ∀ y ∈ underlyingSpace K, y ∉ cell {b, c} → y ∉ cell {c, a} →
      Z.turn y (.cons hadj p) = Z.triTurn y a b c + Z.turn y q := by
    intro y hy h1 h2
    simp only [q, turn, triTurn, Z.inc_symm (Z.pair_mem hc).2.1 hy h1,
      Z.inc_symm (Z.pair_mem hc).2.2 hy h2]
    ring
  have hpc : ∀ v ∈ ({a, b, c} : Finset V), 0 < bary {a, b, c} v := fun v hv => bary_pos hv
  have hmc : bary {a, b, c} ∈ cell {a, b, c} := bary_mem (by simp)
  have hmd : bary {a, b, d} ∈ cell {a, b, d} := bary_mem (by simp)
  have hnd : bary {a, b, d} ∉ cell {a, b, c} :=
    not_mem_cell (bary_pos (v := d) (by simp)) (by simp [had.symm, hbd.symm, hcd.symm])
  have n1 := Z.not_mem_pairs_of_pos hab hbc hac hpc
  have n2 := Z.not_mem_pairs hnd
  rw [hrel _ (cell_subset hc hmc) n1.2.1 n1.2.2, hrel _ (cell_subset hd hmd) n2.2.1 n2.2.2,
    hq c hc, hq d hd, Z.triTurn_eq_zero hc (cell_subset hd hmd) hnd, zero_add]
  intro h
  exact Z.triTurn_ne_zero hab hbc hac hc hmc hpc (by simpa using h)

/-! ### Connectivity through edges -/

/-- A nonempty family of triangles that is closed under passing through edges off the boundary
contains every triangle. -/
theorem triangles_connected {S : Set (Finset V)} {f₀ : Finset V} (h₀ : f₀ ∈ S)
    (hf₀ : f₀ ∈ K.faces) (hc₀ : f₀.card = 3)
    (hS : ∀ f ∈ S, f ∈ K.faces → f.card = 3 → ∀ g ∈ K.faces, g.card = 3 → ∀ a b, a ≠ b →
      a ∈ f → b ∈ f → a ∈ g → b ∈ g → ¬ Bd a b → ¬ Bd b a → g ∈ S)
    {g : Finset V} (hg : g ∈ K.faces) (hc : g.card = 3) : g ∈ S := by
  by_contra hgS
  let W : Set ℂ := Metric.ball 0 1 \ range fun v => Z.ζ (vx v)
  have hW : IsPreconnected W := by
    have hr : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    let Φ := Homeomorph.unitBall (E := ℂ)
    have hfin : ((fun z : ℂ => (Φ z : ℂ)) ⁻¹' range fun v => Z.ζ (vx v)).Finite :=
      (Set.finite_range _).preimage (Subtype.val_injective.comp Φ.injective).injOn
    have h1 := (hfin.countable.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected
    have h2 := h1.image (fun z : ℂ => (Φ z : ℂ)) (by fun_prop)
    convert h2 using 1
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      refine ⟨Φ.symm ⟨z, hz⟩, ?_, by simp⟩
      simpa using hz'
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(Φ w).2, hw⟩
  let A : Set (V → ℝ) := ⋃ f ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ f ∈ S}, cell f
  let B : Set (V → ℝ) := ⋃ f ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ f ∉ S}, cell f
  have hA : IsClosed A := (Set.toFinite _).isClosed_biUnion fun f _ => isClosed_cell f
  have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun f _ => isClosed_cell f
  have hWb : ∀ z ∈ W, ‖z‖ ≤ 1 := fun z hz => (mem_ball_zero_iff.1 hz.1).le
  have hcont : ContinuousOn Z.ρ W := Z.cont_inv.mono fun z hz => by simpa using hWb z hz
  have hX : IsPreconnected (Z.ρ '' W) := hW.image _ hcont
  have hsub : ∀ t ∈ Z.ρ '' W, t ∈ underlyingSpace K ∧ ‖Z.ζ t‖ < 1 ∧ ∀ v, t ≠ vx v := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨Z.inv_mem z (hWb z hz), ?_, fun v h => hz.2 ⟨v, ?_⟩⟩
    · rw [Z.right_inv z (hWb z hz)]; exact mem_ball_zero_iff.1 hz.1
    · simp only [← h, Z.right_inv z (hWb z hz)]
  have hbary : ∀ f ∈ K.faces, f.card = 3 → bary f ∈ Z.ρ '' W := by
    intro f hf h3
    have hm := bary_mem (face_nonempty hf)
    have hK := cell_subset hf hm
    refine ⟨Z.ζ (bary f), ⟨?_, ?_⟩, Z.left_inv _ hK⟩
    · exact mem_ball_zero_iff.2 (Z.norm_lt_of_card hf h3 hm fun v hv => bary_pos hv)
    · rintro ⟨v, hv⟩
      have hv' : vx v = bary f := by
        by_contra h
        exact Z.ζ_ne (Z.vx_mem_space v) hK h (sub_eq_zero.2 hv)
      obtain ⟨w, hw, hwv⟩ : ∃ w ∈ f, w ≠ v := by
        obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := ({v} : Finset V)) (t := f) (by rw [h3]; simp)
        exact ⟨w, hw, by simpa using hw'⟩
      have := bary_pos hw
      rw [← hv', vx_ne hwv] at this
      exact lt_irrefl _ this
  obtain ⟨t, ht, htA, htB⟩ := isPreconnected_closed_iff.1 hX A B hA hB (by
      intro t ht
      obtain ⟨f, hf, htf⟩ := mem_underlyingSpace_iff.1 (hsub t ht).1
      obtain ⟨f', hf', h3, hff'⟩ := Z.exists_triangle hf
      by_cases h : f' ∈ S
      · exact Or.inl (mem_biUnion (show f' ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ f ∈ S} from
          ⟨hf', h3, h⟩) (cell_mono hff' htf))
      · exact Or.inr (mem_biUnion (show f' ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ f ∉ S} from
          ⟨hf', h3, h⟩) (cell_mono hff' htf)))
    ⟨bary f₀, hbary f₀ hf₀ hc₀, mem_biUnion (show f₀ ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ f ∈ S}
      from ⟨hf₀, hc₀, h₀⟩) (bary_mem (face_nonempty hf₀))⟩
    ⟨bary g, hbary g hg hc, mem_biUnion (show g ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ f ∉ S}
      from ⟨hg, hc, hgS⟩) (bary_mem (face_nonempty hg))⟩
  obtain ⟨-, h1, hv⟩ := hsub t ht
  simp only [A, B, mem_iUnion, exists_prop] at htA htB
  obtain ⟨f, ⟨hf, hf3, hfS⟩, htf⟩ := htA
  obtain ⟨f', ⟨hf', hf3', hfS'⟩, htf'⟩ := htB
  have hti : t ∈ cell (f ∩ f') := by
    refine ⟨htf.1, htf.2.1, fun v hv => ?_⟩
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv | hv
    exacts [htf.2.2 v hv, htf'.2.2 v hv]
  have hcard : 1 < (f ∩ f').card := by
    by_contra h
    push Not at h
    obtain ⟨v, -, h⟩ := eq_vx_of_mem_cell hti h
    exact hv v h
  have hlt : (f ∩ f').card ≤ 2 := by
    by_contra h
    push Not at h
    have e1 : f ∩ f' = f := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have e2 : f ∩ f' = f' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hfS' (e2 ▸ e1.symm ▸ hfS)
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (le_antisymm hlt hcard)
  have ha : a ∈ f ∩ f' := by rw [he]; simp
  have hb : b ∈ f ∩ f' := by rw [he]; simp
  rw [Finset.mem_inter] at ha hb
  rw [he] at hti
  have hK := cell_subset hf htf
  refine hfS' (hS f hfS hf hf3 f' hf' hf3' a b hab ha.1 hb.1 ha.2 hb.2 (fun h => ?_) fun h => ?_)
  · exact h1.ne ((Z.norm_eq t hK).2 ⟨a, b, h, hti⟩)
  · exact h1.ne ((Z.norm_eq t hK).2 ⟨b, a, h, by rwa [Finset.pair_comm]⟩)

end DiskChart

end LinearConstraintsConnectedFibresAllDrawings
