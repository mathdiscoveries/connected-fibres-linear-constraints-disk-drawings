/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Angle
public import LinearConstraintsConnectedFibresAllDrawings.Cells
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# A criterion for straight-line drawings of the polygon

Take a family of positively oriented drawn triangles of a complex such that every face of the
complex lies in one of them. Let the boundary vertices lie at the listed points of the polygon, and
the other vertices in its interior. Suppose that no directed edge occurs in two of the triangles,
that each edge of the boundary cycle occurs in the direction of the cycle and not in the opposite
one, and that every other directed edge of a triangle also occurs in the opposite direction. Then
the simplexwise affine map is a homeomorphism onto the polygon. The proof counts angles around a
point.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Real

/-- A family `Q` of positively oriented drawn triangles of the complex `K` on the boundary vertices
and `n` interior vertices, such that every face of `K` lies in one of them. No directed edge
occurs in two triangles, each edge of the boundary cycle occurs in the direction of the cycle only,
and every other directed edge of a triangle also occurs in the opposite direction. The boundary
vertices are drawn at the listed points of `P` and the interior vertices in the interior of `P`. -/
structure OrientedDrawing (P : MarkedConvexPolygon) {n : ℕ}
    (K : AbstractSimplicialComplex (Fin P.m ⊕ Fin n)) (f : Fin P.m ⊕ Fin n → Plane)
    (Q : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Prop) : Prop where
  rot : ∀ a b c, Q a b c → Q b c a
  unique : ∀ a b c d, Q a b c → Q a b d → c = d
  area : ∀ a b c, Q a b c → 0 < signedArea (f a) (f b) (f c)
  rev : ∀ a b c, Q a b c → (∃ d, Q b a d) ∨ ∃ q, a = Sum.inl q ∧ b = Sum.inl (P.next q)
  boundary : ∀ q, ∃ c, Q (Sum.inl q) (Sum.inl (P.next q)) c
  boundary_rev : ∀ q c, ¬ Q (Sum.inl (P.next q)) (Sum.inl q) c
  face : ∀ a b c, Q a b c → {a, b, c} ∈ K.faces
  cover : ∀ g ∈ K.faces, ∃ a b c, Q a b c ∧ g ⊆ {a, b, c}
  inl : ∀ q, f (Sum.inl q) = P.p q
  inr : ∀ i, f (Sum.inr i) ∈ interior P.carrier

/-- The simplexwise affine map with vertex positions `f`. -/
def plMap {V : Type} [Fintype V] (f : V → Plane) (t : V → ℝ) : Plane := ∑ v, t v • f v

theorem continuous_plMap {V : Type} [Fintype V] (f : V → Plane) : Continuous (plMap f) :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

theorem isCompact_underlyingSpace {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) :
    IsCompact (underlyingSpace K) := by
  have hcl : IsClosed (underlyingSpace K) := by
    have h : underlyingSpace K = ⋃ f ∈ K.faces, cell f := by
      ext t; simp [mem_underlyingSpace_iff]
    rw [h]
    exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun f _ => isClosed_cell f
  refine (isCompact_univ_pi (s := fun _ : V => Set.Icc (0 : ℝ) 1)
    fun _ => isCompact_Icc).of_isClosed_subset hcl ?_
  rintro t ⟨h0, h1, -⟩ v -
  exact ⟨h0 v, h1 ▸ Finset.single_le_sum (fun w _ => h0 w) (Finset.mem_univ v)⟩

/-- A supporting line at a point that is not interior. -/
theorem MarkedConvexPolygon.exists_support (P : MarkedConvexPolygon) {p : Plane}
    (hp : p ∈ P.carrier) (hi : p ∉ interior P.carrier) :
    ∃ (w : Plane) (c : ℝ), w ≠ 0 ∧ (∀ x ∈ P.carrier, 0 ≤ aff w c x) ∧ aff w c p = 0 := by
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point P.convex.interior isOpen_interior hi
  set w := (InnerProductSpace.toDual ℝ Plane).symm φ with hw
  have hin : ∀ x, inner ℝ w x = φ x := fun x => by
    rw [hw, InnerProductSpace.toDual_symm_apply]
  obtain ⟨o, ho⟩ := P.interior_nonempty
  refine ⟨-w, -φ p, ?_, fun x hx => ?_, by simp [aff, hin]⟩
  · intro h
    have h := neg_eq_zero.1 h
    have h1 := hφ o ho
    rw [← hin, ← hin, h] at h1
    simp at h1
  · have hcl : P.carrier ⊆ {x | φ x ≤ φ p} := by
      have h1 : closure (interior P.carrier) ⊆ {x | φ x ≤ φ p} :=
        closure_minimal (fun x hx => (hφ x hx).le) (isClosed_le φ.continuous continuous_const)
      rwa [P.convex.closure_interior_eq_closure_of_nonempty_interior ⟨o, ho⟩,
        P.isCompact.isClosed.closure_eq] at h1
    have : φ x ≤ φ p := hcl hx
    simp only [aff, inner_neg_left, hin]; linarith

namespace OrientedDrawing

variable {P : MarkedConvexPolygon} {n : ℕ} {K : AbstractSimplicialComplex (Fin P.m ⊕ Fin n)}
  {f : Fin P.m ⊕ Fin n → Plane}
  {Q : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Prop} (D : OrientedDrawing P K f Q)
include D

theorem distinct {a b c : Fin P.m ⊕ Fin n} (h : Q a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have := D.area _ _ _ h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp only [signedArea] at this; linarith
  · rintro rfl; simp at this
  · rintro rfl; simp at this

theorem mem (v : Fin P.m ⊕ Fin n) : f v ∈ P.carrier := by
  rcases v with q | i
  · rw [D.inl]; exact P.p_mem q
  · exact interior_subset (D.inr i)

theorem unique_rev {a b c d : Fin P.m ⊕ Fin n} (h : Q a b c) (h' : Q d b c) : a = d :=
  D.unique _ _ _ _ (D.rot _ _ _ h) (D.rot _ _ _ h')

theorem unique_mid {a b c d : Fin P.m ⊕ Fin n} (h : Q a b c) (h' : Q a d c) : b = d :=
  D.unique _ _ _ _ (D.rot _ _ _ (D.rot _ _ _ h)) (D.rot _ _ _ (D.rot _ _ _ h'))

/-- The sum of a cell is the sum of its three terms. -/
theorem plMap_eq {a b c : Fin P.m ⊕ Fin n} (h : Q a b c) {t : Fin P.m ⊕ Fin n → ℝ}
    (ht : t ∈ cell {a, b, c}) :
    t a + t b + t c = 1 ∧ plMap f t = t a • f a + t b • f b + t c • f c := by
  obtain ⟨h1, h2, h3⟩ := D.distinct h
  have hs : ∀ {M : Type} [AddCommMonoid M] (g : Fin P.m ⊕ Fin n → M),
      (∀ v, v ∉ ({a, b, c} : Finset _) → g v = 0) → ∑ v, g v = g a + g b + g c := by
    intro M _ g hg
    rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun v _ hv => hg v hv,
      Finset.sum_insert (by simp [h1, h3]), Finset.sum_insert (by simp [h2]),
      Finset.sum_singleton, add_assoc]
  constructor
  · rw [← hs t ht.2.2]; exact ht.2.1
  · exact hs (fun v => t v • f v) fun v hv => by rw [ht.2.2 v hv, zero_smul]

/-- The barycentric coordinates are ratios of areas. -/
theorem area_coord {a b c : Fin P.m ⊕ Fin n} (h : Q a b c) {t : Fin P.m ⊕ Fin n → ℝ}
    (ht : t ∈ cell {a, b, c}) :
    signedArea (f a) (f b) (plMap f t) = t c * signedArea (f a) (f b) (f c) ∧
      signedArea (f b) (f c) (plMap f t) = t a * signedArea (f a) (f b) (f c) ∧
      signedArea (f c) (f a) (plMap f t) = t b * signedArea (f a) (f b) (f c) := by
  obtain ⟨hs, hp⟩ := D.plMap_eq h ht
  rw [hp]
  have e : t a = 1 - t b - t c := by linarith
  simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem injOn_cell {a b c : Fin P.m ⊕ Fin n} (h : Q a b c) {s t : Fin P.m ⊕ Fin n → ℝ}
    (hs : s ∈ cell {a, b, c}) (ht : t ∈ cell {a, b, c}) (he : plMap f s = plMap f t) : s = t := by
  have hA := (D.area _ _ _ h).ne'
  have h1 := D.area_coord h hs
  have h2 := D.area_coord h ht
  rw [he] at h1
  funext v
  by_cases hv : v ∈ ({a, b, c} : Finset _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mul_right_cancel₀ hA (h1.2.1.symm.trans h2.2.1)
    · exact mul_right_cancel₀ hA (h1.2.2.symm.trans h2.2.2)
    · exact mul_right_cancel₀ hA (h1.1.symm.trans h2.1)
  · rw [hs.2.2 v hv, ht.2.2 v hv]

/-- A point of a closed triangle is the image of a point of its cell. -/
theorem exists_preimage {a b c : Fin P.m ⊕ Fin n} (h : Q a b c) {p : Plane}
    (h1 : 0 ≤ signedArea (f a) (f b) p) (h2 : 0 ≤ signedArea (f b) (f c) p)
    (h3 : 0 ≤ signedArea (f c) (f a) p) : ∃ t ∈ cell {a, b, c}, plMap f t = p := by
  have hA := D.area _ _ _ h
  obtain ⟨n1, n2, n3⟩ := D.distinct h
  set A := signedArea (f a) (f b) (f c)
  let t : Fin P.m ⊕ Fin n → ℝ := fun v => if v = a then signedArea (f b) (f c) p / A else
    if v = b then signedArea (f c) (f a) p / A else
    if v = c then signedArea (f a) (f b) p / A else 0
  have ta : t a = signedArea (f b) (f c) p / A := by simp [t]
  have tb : t b = signedArea (f c) (f a) p / A := by simp [t, n1.symm]
  have tc : t c = signedArea (f a) (f b) p / A := by simp [t, n3.symm, n2.symm]
  have ht : t ∈ cell {a, b, c} := by
    refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
    · simp only [t]; split_ifs <;> positivity
    · rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) (fun v _ hv => ?_),
        Finset.sum_insert (by simp [n1, n3]), Finset.sum_insert (by simp [n2]),
        Finset.sum_singleton, ta, tb, tc, ← add_div, ← add_div, div_eq_one_iff_eq hA.ne']
      · simp only [A, signedArea]; ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [t, hv]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [t, hv]
  refine ⟨t, ht, ?_⟩
  rw [(D.plMap_eq h ht).2, ta, tb, tc]
  have h' := congrArg (fun x => A⁻¹ • x) (signedArea_smul (f a) (f b) (f c) p)
  simp only [A, inv_smul_smul₀ hA.ne', smul_add, smul_smul, ← div_eq_inv_mul] at h'
  rw [signedArea_rot p (f b) (f c), ← signedArea_rot (f c) (f a) p] at h'
  exact h'.symm

/-! ### Angle sums -/

open Classical in
/-- The sum of a function of ordered triangles over all of them. -/
def triSum (Q : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Prop)
    (g : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if Q a b c then g a b c else 0

theorem triSum_rot (g : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → ℝ) :
    triSum Q (fun a b c => g b c a) = triSum Q g := by
  classical
  unfold triSum
  have : ∀ a b c, (if Q a b c then g b c a else 0) = if Q b c a then g b c a else 0 := by
    intro a b c
    by_cases h : Q a b c
    · simp [h, D.rot _ _ _ h]
    · have h' : ¬ Q b c a := fun h' => h (D.rot _ _ _ (D.rot _ _ _ h'))
      simp [h, h']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => this a b c

/-- The angles of all directed edges add up to the turn of the boundary. -/
theorem triSum_edge {o : Plane} (ho : o ∈ interior P.carrier) :
    triSum Q (fun a b _ => cang (f a - o) (f b - o)) = 2 * π := by
  classical
  let e : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → ℝ := fun a b => if ∃ c, Q a b c then 1 else 0
  let g : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → ℝ := fun a b => cang (f a - o) (f b - o)
  let B : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → ℝ := fun a b =>
    if ∃ q, a = Sum.inl q ∧ b = Sum.inl (P.next q) then 1 else 0
  have h1 : triSum Q (fun a b _ => cang (f a - o) (f b - o)) = ∑ a, ∑ b, e a b * g a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : ∃ c, Q a b c
    · obtain ⟨c, hc⟩ := h
      rw [Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)]
      · simp only [hc, e, ite_true, show ∃ c, Q a b c from ⟨c, hc⟩, one_mul]; rfl
      · rw [ite_eq_right]; exact fun h => hd (D.unique _ _ _ _ h hc)
    · push Not at h
      simp [e, h]
  have hsym : ∑ a, ∑ b, e b a * g a b = -∑ a, ∑ b, e a b * g a b := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [g]
    rw [cang_symm]; ring
  have hB : ∀ a b, e a b - e b a = B a b - B b a := by
    intro a b
    have hBe : ∀ a b, B a b = 1 → e a b = 1 ∧ e b a = 0 := by
      intro a b h
      have hq : ∃ q, a = Sum.inl q ∧ b = Sum.inl (P.next q) := by
        by_contra h'; simp [B, h'] at h
      obtain ⟨q, rfl, rfl⟩ := hq
      have h2 : ¬ ∃ c, Q (Sum.inl (P.next q)) (Sum.inl q) c := by
        push Not; exact D.boundary_rev q
      exact ⟨by simp only [e, D.boundary q, ite_true], by simp only [e, h2, ite_false]⟩
    have hB01 : ∀ a b, B a b = 0 ∨ B a b = 1 := fun a b => by
      simp only [B]; split_ifs <;> simp
    rcases hB01 a b with h | h
    · rcases hB01 b a with h' | h'
      · have hiff : (∃ c, Q a b c) ↔ ∃ c, Q b a c := by
          constructor
          · rintro ⟨c, hc⟩
            rcases D.rev _ _ _ hc with h1 | h1
            · exact h1
            · simp [B, h1] at h
          · rintro ⟨c, hc⟩
            rcases D.rev _ _ _ hc with h1 | h1
            · exact h1
            · simp [B, h1] at h'
        simp only [e, hiff, h, h']; ring
      · rw [h, h', (hBe _ _ h').1, (hBe _ _ h').2]
    · have h' : B b a = 0 := by
        rcases hB01 b a with h' | h'
        · exact h'
        · have := (hBe _ _ h).1; have := (hBe _ _ h').2; linarith
      rw [h, h', (hBe _ _ h).1, (hBe _ _ h).2]
  have hsymB : ∑ a, ∑ b, B b a * g a b = -∑ a, ∑ b, B a b * g a b := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [g]
    rw [cang_symm]; ring
  have h2 : ∑ a, ∑ b, e a b * g a b = ∑ a, ∑ b, B a b * g a b := by
    have : ∑ a, ∑ b, (e a b - e b a) * g a b = ∑ a, ∑ b, (B a b - B b a) * g a b := by
      simp only [hB]
    simp only [sub_mul, Finset.sum_sub_distrib, hsym, hsymB] at this
    linarith
  have h3 : ∑ a, ∑ b, B a b * g a b = ∑ q, cang (P.p q - o) (P.p (P.next q) - o) := by
    rw [Fintype.sum_sum_type]
    have h4 : ∀ i : Fin n, ∑ b, B (Sum.inr i) b * g (Sum.inr i) b = 0 := fun i =>
      Finset.sum_eq_zero fun b _ => by simp [B]
    simp only [h4, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (Sum.inl (P.next q)) (fun b _ hb => ?_) (by simp)]
    · have : ∃ q', (Sum.inl q : Fin P.m ⊕ Fin n) = Sum.inl q' ∧
        (Sum.inl (P.next q) : Fin P.m ⊕ Fin n) = Sum.inl (P.next q') := ⟨q, rfl, rfl⟩
      simp only [B, this, ite_true, one_mul, g, D.inl]
    · have : ¬ ∃ q', (Sum.inl q : Fin P.m ⊕ Fin n) = Sum.inl q' ∧ b = Sum.inl (P.next q') := by
        rintro ⟨q', h1, h2⟩
        rw [← Sum.inl_injective h1] at h2
        exact hb h2
      simp only [B, this, ite_false, zero_mul]
  rw [h1, h2, h3, P.boundary_cang ho]

/-- The angles of all ordered triangles add up to `6π`. -/
theorem triSum_triAngle {o : Plane} (ho : o ∈ interior P.carrier) :
    triSum Q (fun a b c => triAngle o (f a) (f b) (f c)) = 6 * π := by
  classical
  have h0 := D.triSum_edge ho
  have h1 := D.triSum_rot fun a b _ => cang (f a - o) (f b - o)
  have h2 := D.triSum_rot fun a b c => cang (f b - o) (f c - o)
  have h3 : triSum Q (fun a b c => triAngle o (f a) (f b) (f c)) =
      triSum Q (fun a b _ => cang (f a - o) (f b - o)) +
      triSum Q (fun a b c => cang (f b - o) (f c - o)) +
      triSum Q (fun a b c => cang (f c - o) (f a - o)) := by
    unfold triSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : Q a b c
    · simp [h, triAngle]
    · simp [h]
  rw [h3, h2, h1, h0]; ring

open Classical in
/-- The part of the angle sum that comes from the triangles whose cell contains `t`. -/
def local_ (_D : OrientedDrawing P K f Q) (o : Plane) (t : Fin P.m ⊕ Fin n → ℝ) : ℝ :=
  triSum Q fun a b c => if t ∈ cell {a, b, c} then triAngle o (f a) (f b) (f c) else 0

theorem cell_rot (a b c : Fin P.m ⊕ Fin n) : (cell {b, c, a} : Set _) = cell {a, b, c} := by
  congr 1; ext x; simp; tauto

theorem cell_swap (a b c : Fin P.m ⊕ Fin n) : (cell {b, a, c} : Set _) = cell {a, b, c} := by
  congr 1; ext x; simp; tauto

/-- If a sum of nonnegative terms over ordered triangles contains given different ones, it is at
least their sum. -/
theorem le_triSum {g : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → ℝ}
    (hg : ∀ a b c, Q a b c → 0 ≤ g a b c)
    (s : Finset ((Fin P.m ⊕ Fin n) × (Fin P.m ⊕ Fin n) × (Fin P.m ⊕ Fin n)))
    (hs : ∀ x ∈ s, Q x.1 x.2.1 x.2.2) : ∑ x ∈ s, g x.1 x.2.1 x.2.2 ≤ triSum Q g := by
  classical
  have h1 : triSum Q g = ∑ x : (Fin P.m ⊕ Fin n) × (Fin P.m ⊕ Fin n) × (Fin P.m ⊕ Fin n),
      if Q x.1 x.2.1 x.2.2 then g x.1 x.2.1 x.2.2 else 0 := by
    simp only [triSum, Fintype.sum_prod_type]
  rw [h1]
  calc _ = ∑ x ∈ s, if Q x.1 x.2.1 x.2.2 then g x.1 x.2.1 x.2.2 else 0 :=
        Finset.sum_congr rfl fun x hx => by simp [hs x hx]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
        split_ifs with h
        exacts [hg _ _ _ h, le_rfl]

theorem local_nonneg (o : Plane) (t : Fin P.m ⊕ Fin n → ℝ) :
    ∀ a b c, Q a b c → 0 ≤ (open Classical in
      if t ∈ cell {a, b, c} then triAngle o (f a) (f b) (f c) else 0) := by
  intro a b c h
  split_ifs
  exacts [(triAngle_nonneg (D.area _ _ _ h)).1, le_rfl]

/-- The angles around an interior vertex add up to at least `2π`. -/
theorem vertex_sum {v : Fin P.m ⊕ Fin n} (hv : ∃ i, v = Sum.inr i) :
    2 * π ≤ open Classical in ∑ b, ∑ c,
      if Q v b c then triAngle (f v) (f v) (f b) (f c) else 0 := by
  classical
  obtain ⟨i, rfl⟩ := hv
  set v : Fin P.m ⊕ Fin n := Sum.inr i with hvd
  have hnb : ∀ b : Fin P.m ⊕ Fin n, ¬ ∃ q, v = Sum.inl q ∧ b = Sum.inl (P.next q) := fun b => by
    rintro ⟨q, h, -⟩; exact Sum.inr_ne_inl h
  have hnb' : ∀ b : Fin P.m ⊕ Fin n, ¬ ∃ q, b = Sum.inl q ∧ v = Sum.inl (P.next q) := fun b => by
    rintro ⟨q, -, h⟩; exact Sum.inr_ne_inl h
  let L := {b // ∃ c, Q v b c}
  have hne : Nonempty L := by
    obtain ⟨a, b, c, h, hs⟩ := D.cover _ (K.singleton_mem v)
    have := hs (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h'
    · exact ⟨⟨b, c, h' ▸ h⟩⟩
    · exact ⟨⟨c, a, h' ▸ D.rot _ _ _ h⟩⟩
    · exact ⟨⟨a, b, h' ▸ D.rot _ _ _ (D.rot _ _ _ h)⟩⟩
  -- the successor in the link
  have hsucc : ∀ b : L, ∃ c, Q v b.1 c ∧ ∃ d, Q v c d := by
    rintro ⟨b, c, h⟩
    refine ⟨c, h, ?_⟩
    rcases D.rev _ _ _ (D.rot _ _ _ (D.rot _ _ _ h)) with ⟨d, hd⟩ | h'
    · exact ⟨d, hd⟩
    · exact absurd h' (hnb' c)
  choose s hs1 hs2 using hsucc
  let σ : L → L := fun b => ⟨s b, hs2 b⟩
  have hσ : Function.Injective σ := by
    intro b b' h
    have h : s b = s b' := congrArg Subtype.val h
    exact Subtype.ext (D.unique_mid (hs1 b) (h ▸ hs1 b'))
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hσ
  have hang : ∀ b : L, triAngle (f v) (f v) (f b) (f (s b)) =
      signedAngle (f b - f v) (f (s b) - f v) ∧ 0 < triAngle (f v) (f v) (f b) (f (s b)) ∧
      triAngle (f v) (f v) (f b) (f (s b)) < π := fun b => triAngle_corner (D.area _ _ _ (hs1 b))
  have hsum : ∑ b, ∑ c, (if Q v b c then triAngle (f v) (f v) (f b) (f c) else 0) =
      ∑ b : L, signedAngle (f b - f v) (f (s b) - f v) := by
    have h1 : ∀ b, b ∉ (Finset.univ.filter fun b => ∃ c, Q v b c) →
        ∑ c, (if Q v b c then triAngle (f v) (f v) (f b) (f c) else 0) = 0 := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hb
      exact Finset.sum_eq_zero fun c _ => by simp [hb c]
    rw [← Finset.sum_subset (Finset.subset_univ _) fun b _ hb => h1 b hb]
    rw [Finset.sum_subtype (p := fun b => ∃ c, Q v b c) _ (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (s b) (fun c _ hc => ?_) (by simp)]
    · simp only [hs1 b, ite_true, (hang b).1]
    · rw [ite_eq_right]; exact fun h => hc (D.unique _ _ _ _ h (hs1 b))
  rw [hsum]
  have hnz : ∀ b : L, f b - f v ≠ 0 := by
    rintro ⟨b, c, h⟩ h0
    have := D.area _ _ _ h
    rw [sub_eq_zero.1 h0] at this
    simp only [signedArea] at this; linarith
  obtain ⟨m, hm⟩ := exists_int_of_exp (x := ∑ b : L, signedAngle (f b - f v) (f (s b) - f v)) (by
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    have h1 : ∀ b : L, Complex.exp ((signedAngle (f b - f v) (f (s b) - f v) : ℝ) * Complex.I) =
        dirC (f (σ b) - f v) / dirC (f b - f v) := fun b => exp_angle (hnz b) (hnz (σ b))
    rw [Finset.prod_congr rfl fun b _ => h1 b, Finset.prod_div_distrib,
      hbij.prod_comp (fun b : L => dirC (f b - f v)), div_self]
    exact Finset.prod_ne_zero_iff.2 fun b _ => dirC_ne (hnz b))
  have hpos : 0 < ∑ b : L, signedAngle (f b - f v) (f (s b) - f v) :=
    Finset.sum_pos (fun b _ => by rw [← (hang b).1]; exact (hang b).2.1) Finset.univ_nonempty
  rw [hm] at hpos ⊢
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < m := by
    by_contra h
    have : (m : ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast h1)
  nlinarith

/-- An edge that carries an interior point has triangles on both sides. -/
theorem both_sides {a b c : Fin P.m ⊕ Fin n} (h : Q a b c) {p : Plane} (hp : p ∈ interior P.carrier)
    (h0 : signedArea (f a) (f b) p = 0) : ∃ d, Q b a d := by
  rcases D.rev _ _ _ h with h' | ⟨q, rfl, rfl⟩
  · exact h'
  · rw [D.inl, D.inl] at h0
    exact absurd h0 (P.area_next_pos q hp).ne'

/-- Each point over an interior point takes at least `6π` of the angle sum. -/
theorem le_local {t : Fin P.m ⊕ Fin n → ℝ} (ht : t ∈ underlyingSpace K)
    (hi : plMap f t ∈ interior P.carrier) : 6 * π ≤ D.local_ (plMap f t) t := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨g, hg, htg⟩ := mem_underlyingSpace_iff.1 ht
  obtain ⟨a, b, c, hQ, hsub⟩ := D.cover g hg
  replace htg := cell_mono hsub htg
  -- reduce to the pattern of zeros
  have hnn := htg.1
  have three : ∀ a b c, Q a b c → t ∈ cell {a, b, c} → 0 < t a → 0 < t b → 0 < t c →
      6 * π ≤ D.local_ (plMap f t) t := by
    intro a b c hQ htg pa pb pc
    have hA := D.area _ _ _ hQ
    obtain ⟨e1, e2, e3⟩ := D.area_coord hQ htg
    have hT := triAngle_inside hA (p := plMap f t) (by rw [e1]; positivity)
      (by rw [e2]; positivity) (by rw [e3]; positivity)
    obtain ⟨n1, n2, n3⟩ := D.distinct hQ
    have := D.le_triSum (D.local_nonneg (plMap f t) t) {(a, b, c), (b, c, a), (c, a, b)} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hQ, D.rot _ _ _ hQ, D.rot _ _ _ (D.rot _ _ _ hQ)])
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_insert (by simp [n1, n2, n3, n1.symm, n2.symm, n3.symm]),
      Finset.sum_insert (by simp [n1, n2, n3, n1.symm, n2.symm, n3.symm]), Finset.sum_singleton]
    simp only [D.cell_rot a b c, ← D.cell_rot c a b, htg, ite_true,
      ← triAngle_rot _ (f a) (f b) (f c),
      triAngle_rot _ (f c) (f a) (f b), hT]
    ring
  have two : ∀ a b c, Q a b c → t ∈ cell {a, b, c} → 0 < t a → 0 < t b → t c = 0 →
      6 * π ≤ D.local_ (plMap f t) t := by
    intro a b c hQ htg pa pb pc
    have hA := D.area _ _ _ hQ
    obtain ⟨hs, hp⟩ := D.plMap_eq hQ htg
    rw [pc, zero_smul, add_zero] at hp
    rw [pc, add_zero] at hs
    obtain ⟨d, hd⟩ := D.both_sides hQ hi (by rw [(D.area_coord hQ htg).1, pc, zero_mul])
    have hA' := D.area _ _ _ hd
    have hT := triAngle_side hA (p := plMap f t) pa (by linarith)
      (by rw [hp, show 1 - t a = t b by linarith])
    have hT' := triAngle_side hA' (p := plMap f t) pb (by linarith)
      (by rw [hp, show 1 - t b = t a by linarith, add_comm])
    have htd : t ∈ cell {b, a, d} := by
      refine ⟨htg.1, htg.2.1, fun v hv => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      by_cases hvc : v = c
      · rw [hvc, pc]
      · exact htg.2.2 v (by simp [hv.1, hv.2.1, hvc])
    obtain ⟨n1, n2, n3⟩ := D.distinct hQ
    obtain ⟨k1, k2, k3⟩ := D.distinct hd
    have := D.le_triSum (D.local_nonneg (plMap f t) t)
      {(a, b, c), (b, c, a), (c, a, b), (b, a, d), (a, d, b), (d, b, a)} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hQ, D.rot _ _ _ hQ, D.rot _ _ _ (D.rot _ _ _ hQ), hd, D.rot _ _ _ hd,
        D.rot _ _ _ (D.rot _ _ _ hd)])
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_insert (by
        simp [n1, n2, n3, k1, k2, k3, n1.symm, n2.symm, n3.symm, k2.symm, k3.symm]),
      Finset.sum_insert (by
        simp [n1, n2, n3, k1, k2, k3, n1.symm, n2.symm, n3.symm, k2.symm, k3.symm]),
      Finset.sum_insert (by
        simp [n1, n2, n3, k1, k2, k3, n1.symm, n2.symm, n3.symm, k2.symm, k3.symm]),
      Finset.sum_insert (by
        simp [n1, n2, n3, k1, k2, k3, n1.symm, n2.symm, n3.symm, k2.symm, k3.symm]),
      Finset.sum_insert (by
        simp [n1, n2, n3, k1, k2, k3, n1.symm, n2.symm, n3.symm, k2.symm, k3.symm]),
      Finset.sum_singleton]
    simp only [D.cell_rot a b c, ← D.cell_rot c a b, htg, ite_true,
      ← triAngle_rot _ (f a) (f b) (f c),
      triAngle_rot _ (f c) (f a) (f b), hT, D.cell_rot b a d, ← D.cell_rot d b a, htd,
      ← triAngle_rot _ (f b) (f a) (f d), triAngle_rot _ (f d) (f b) (f a), hT']
    ring
  have one : ∀ a b c, Q a b c → t ∈ cell {a, b, c} → 0 < t a → t b = 0 → t c = 0 →
      6 * π ≤ D.local_ (plMap f t) t := by
    intro a b c hQ htg pa pb pc
    obtain ⟨hs, hp⟩ := D.plMap_eq hQ htg
    rw [pb, pc, add_zero, add_zero] at hs
    rw [pb, pc, hs, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hp
    have hzero : ∀ v, v ≠ a → t v = 0 := by
      intro v hv
      by_cases h1 : v = b
      · rw [h1, pb]
      by_cases h2 : v = c
      · rw [h2, pc]
      exact htg.2.2 v (by simp [hv, h1, h2])
    have hmem : ∀ b c, t ∈ cell {a, b, c} := fun b c =>
      ⟨htg.1, htg.2.1, fun v hv => hzero v (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv; exact hv.1)⟩
    have hv : ∃ i, a = Sum.inr i := by
      rcases a with q | i
      · rw [hp, D.inl] at hi
        have := P.area_next_pos q hi
        simp at this
      · exact ⟨i, rfl⟩
    have h2π := D.vertex_sum hv
    -- the three positions of the vertex
    set G : Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → Fin P.m ⊕ Fin n → ℝ := fun x b c =>
      if x = a then triAngle (f a) (f x) (f b) (f c) else 0 with hG
    have hGsum : triSum Q G = ∑ b, ∑ c,
        if Q a b c then triAngle (f a) (f a) (f b) (f c) else 0 := by
      unfold triSum
      rw [Finset.sum_eq_single a (fun x _ hx => ?_) (by simp)]
      · simp [hG]
      · exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [hG, hx]
    have hloc : ∀ x y z, Q x y z → G x y z + G y z x + G z x y ≤
        if t ∈ cell {x, y, z} then triAngle (plMap f t) (f x) (f y) (f z) else 0 := by
      intro x y z hxyz
      obtain ⟨n1, n2, n3⟩ := D.distinct hxyz
      have h0 := D.local_nonneg (plMap f t) t _ _ _ hxyz
      by_cases hx : x = a
      · subst hx
        simp only [hG, n1.symm, n3.symm, ite_true, ite_false, add_zero, hmem y z, hp]; exact le_rfl
      · by_cases hy : y = a
        · subst hy
          simp only [hG, n1, n2.symm, ite_true, ite_false, add_zero, zero_add, ← D.cell_rot x y z,
            hmem z x, hp, ← triAngle_rot]
          exact le_rfl
        · by_cases hz : z = a
          · subst hz
            simp only [hG, n2, n3, ite_true, ite_false, zero_add, D.cell_rot z x y, hmem x y, hp,
              triAngle_rot _ (f z) (f x) (f y)]
            exact le_rfl
          · simp only [hG, hx, hy, hz, ite_false, add_zero]
            exact h0
    have r1 := D.triSum_rot G
    have r2 := D.triSum_rot fun x y z => G y z x
    have hle : triSum Q G + triSum Q (fun x y z => G y z x) + triSum Q (fun x y z => G z x y) ≤
        D.local_ (plMap f t) t := by
      unfold local_ triSum
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases h : Q x y z
      · simpa only [h, ite_true] using hloc x y z h
      · simp [h]
    rw [r2, r1, hGsum] at hle
    linarith
  -- all cases up to rotation
  have hs := (D.plMap_eq hQ htg).1
  have hQ' := D.rot _ _ _ hQ
  have hQ'' := D.rot _ _ _ hQ'
  have htg' : t ∈ cell {b, c, a} := by rw [D.cell_rot]; exact htg
  have htg'' : t ∈ cell {c, a, b} := by rw [D.cell_rot]; exact htg'
  rcases (hnn a).eq_or_lt with ha | ha <;> rcases (hnn b).eq_or_lt with hb | hb <;>
    rcases (hnn c).eq_or_lt with hc | hc
  · linarith
  · exact one _ _ _ hQ'' htg'' hc ha.symm hb.symm
  · exact one _ _ _ hQ' htg' hb hc.symm ha.symm
  · exact two _ _ _ hQ' htg' hb hc ha.symm
  · exact one _ _ _ hQ htg ha hb.symm hc.symm
  · exact two _ _ _ hQ'' htg'' hc ha hb.symm
  · exact two _ _ _ hQ htg ha hb hc.symm
  · exact three _ _ _ hQ htg ha hb hc

theorem injOn_interior {s t : Fin P.m ⊕ Fin n → ℝ} (hs : s ∈ underlyingSpace K)
    (ht : t ∈ underlyingSpace K) (hi : plMap f t ∈ interior P.carrier)
    (he : plMap f s = plMap f t) : s = t := by
  classical
  by_contra hne
  have h1 := D.le_local ht hi
  have h2 := D.le_local hs (he ▸ hi)
  rw [he] at h2
  have h3 := D.triSum_triAngle hi
  have h4 : D.local_ (plMap f t) s + D.local_ (plMap f t) t ≤
      triSum Q (fun a b c => triAngle (plMap f t) (f a) (f b) (f c)) := by
    unfold local_ triSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases h : Q x y z
    · have h0 := (triAngle_nonneg (p := plMap f t) (D.area _ _ _ h)).1
      by_cases hsc : s ∈ cell {x, y, z}
      · by_cases htc : t ∈ cell {x, y, z}
        · exact absurd (D.injOn_cell h hsc htc he) hne
        · simp [h, hsc, htc]
      · by_cases htc : t ∈ cell {x, y, z}
        · simp [h, hsc, htc]
        · simpa [h, hsc, htc] using h0
    · simp [h]
  have := Real.pi_pos
  linarith

theorem surjOn_interior {p : Plane} (hp : p ∈ interior P.carrier) :
    ∃ t ∈ underlyingSpace K, plMap f t = p := by
  classical
  have h := D.triSum_triAngle hp
  have hne : triSum Q (fun a b c => triAngle p (f a) (f b) (f c)) ≠ 0 := by
    rw [h]; have := Real.pi_pos; positivity
  unfold triSum at hne
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hQ : Q a b c := by by_contra h; simp [h] at hc
  simp only [hQ, ite_true] at hc
  obtain ⟨h1, h2, h3⟩ := (triAngle_nonneg (D.area _ _ _ hQ)).2 hc
  obtain ⟨t, ht, htp⟩ := D.exists_preimage hQ h1 h2 h3
  exact ⟨t, cell_subset (D.face _ _ _ hQ) ht, htp⟩

theorem plMap_mem {t : Fin P.m ⊕ Fin n → ℝ} (ht : t ∈ underlyingSpace K) :
    plMap f t ∈ P.carrier :=
  P.convex.sum_mem (fun v _ => ht.1 v) ht.2.1 fun v _ => D.mem v

/-- The points over the boundary are those of the boundary edges. -/
theorem mem_interior_iff {t : Fin P.m ⊕ Fin n → ℝ} (ht : t ∈ underlyingSpace K) :
    plMap f t ∉ interior P.carrier ↔ ∃ q, t ∈ cell {Sum.inl q, Sum.inl (P.next q)} := by
  constructor
  · intro hi
    obtain ⟨w, d, hw, hwP, hw0⟩ := P.exists_support (D.plMap_mem ht) hi
    have hsum : ∑ v, t v * aff w d (f v) = 0 := by
      rw [← aff_sum _ _ _ ht.2.1]; exact hw0
    have hz : ∀ v, 0 < t v → aff w d (f v) = 0 := by
      intro v hv
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
        mul_nonneg (ht.1 v) (hwP _ (D.mem v))).1 hsum v (Finset.mem_univ v)
      exact (mul_eq_zero.1 this).resolve_left hv.ne'
    have hbd : ∀ v, 0 < t v → ∃ q, v = Sum.inl q := by
      rintro (q | i) hv
      · exact ⟨q, rfl⟩
      · exact absurd (hz _ hv) (aff_pos_of_interior hw hwP (D.inr i)).ne'
    obtain ⟨g, hg, htg⟩ := mem_underlyingSpace_iff.1 ht
    obtain ⟨a, b, c, hQ, hsub⟩ := D.cover g hg
    replace htg := cell_mono hsub htg
    have hA := D.area _ _ _ hQ
    -- a pair of positive coordinates
    have pair : ∀ a b c, Q a b c → t ∈ cell {a, b, c} → 0 < t a → t c = 0 →
        ∃ q, t ∈ cell {Sum.inl q, Sum.inl (P.next q)} := by
      intro a b c hQ htg pa pc
      have hta : t ∈ cell {a, b} := ⟨htg.1, htg.2.1, fun v hv => by
        by_cases h : v = c
        · rw [h, pc]
        · refine htg.2.2 v ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
          exact ⟨hv.1, hv.2, h⟩⟩
      rcases (htg.1 b).eq_or_lt with pb | pb
      · obtain ⟨q, rfl⟩ := hbd a pa
        refine ⟨q, hta.1, hta.2.1, fun v hv => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        by_cases h : v = b
        · rw [h, ← pb]
        · exact hta.2.2 v (by simp [hv.1, h])
      · rcases D.rev _ _ _ hQ with ⟨d', hd⟩ | ⟨q, rfl, rfl⟩
        · exfalso
          have e1 := D.area _ _ _ hQ
          have e2 := D.area _ _ _ hd
          have i := area_four w d (f a) (f c) (f b) (f d')
          have z1 := hz a pa
          have z2 := hz b pb
          have c1 := hwP _ (D.mem c)
          have c2 := hwP _ (D.mem d')
          rw [z1, z2] at i
          rw [signedArea_rot] at e2
          have e3 : signedArea (f a) (f b) (f d') < 0 := by
            have := D.area _ _ _ hd
            rw [signedArea_swap] at this; linarith
          have e4 : signedArea (f a) (f c) (f b) < 0 := by rw [signedArea_swap']; linarith
          have c0 : aff w d (f c) = 0 := by nlinarith
          exact hw (aff_eq_zero_of_three e1.ne' z1 z2 c0).1
        · exact ⟨q, hta⟩
    have hQ' := D.rot _ _ _ hQ
    have hQ'' := D.rot _ _ _ hQ'
    have htg' : t ∈ cell {b, c, a} := by rw [D.cell_rot]; exact htg
    have htg'' : t ∈ cell {c, a, b} := by rw [D.cell_rot]; exact htg'
    have hs := (D.plMap_eq hQ htg).1
    rcases (ht.1 a).eq_or_lt with ha | ha <;> rcases (ht.1 b).eq_or_lt with hb | hb <;>
      rcases (ht.1 c).eq_or_lt with hc | hc
    · linarith
    · exact pair _ _ _ hQ'' htg'' hc hb.symm
    · exact pair _ _ _ hQ' htg' hb ha.symm
    · exact pair _ _ _ hQ' htg' hb ha.symm
    · exact pair _ _ _ hQ htg ha hc.symm
    · exact pair _ _ _ hQ'' htg'' hc hb.symm
    · exact pair _ _ _ hQ htg ha hc.symm
    · exact absurd (aff_eq_zero_of_three hA.ne' (hz a ha) (hz b hb) (hz c hc)).1 hw
  · rintro ⟨q, hq⟩ hi
    have h1 := P.area_next_pos q hi
    rw [signedArea_eq_aff, plMap, aff_sum _ _ _ hq.2.1] at h1
    refine h1.ne' (Finset.sum_eq_zero fun v _ => ?_)
    by_cases hv : v ∈ ({Sum.inl q, Sum.inl (P.next q)} : Finset (Fin P.m ⊕ Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [D.inl, ← signedArea_eq_aff]; simp
      · rw [D.inl, ← signedArea_eq_aff]; simp
    · rw [hq.2.2 v hv, zero_mul]

theorem edge_coords {q : Fin P.m} {t : Fin P.m ⊕ Fin n → ℝ}
    (ht : t ∈ cell {Sum.inl q, Sum.inl (P.next q)}) :
    t (Sum.inl q) + t (Sum.inl (P.next q)) = 1 ∧
      plMap f t = t (Sum.inl q) • P.p q + t (Sum.inl (P.next q)) • P.p (P.next q) := by
  have hne : (Sum.inl q : Fin P.m ⊕ Fin n) ≠ Sum.inl (P.next q) := fun h =>
    P.next_ne q (Sum.inl_injective h).symm
  constructor
  · rw [← ht.2.1, ← Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ht.2.2 v hv,
      Finset.sum_pair hne]
  · rw [plMap, ← Finset.sum_subset (Finset.subset_univ {Sum.inl q, Sum.inl (P.next q)})
      fun v _ hv => by rw [ht.2.2 v hv, zero_smul], Finset.sum_pair hne, D.inl, D.inl]

theorem injOn : InjOn (plMap f) (underlyingSpace K) := by
  intro s hs t ht he
  by_cases hi : plMap f t ∈ interior P.carrier
  · exact D.injOn_interior hs ht hi he
  · obtain ⟨q, hq⟩ := (D.mem_interior_iff ht).1 hi
    obtain ⟨r, hr⟩ := (D.mem_interior_iff hs).1 (he ▸ hi)
    by_cases hqr : q = r
    · subst hqr
      obtain ⟨c, hc⟩ := D.boundary q
      have hsub : ({Sum.inl q, Sum.inl (P.next q)} : Finset (Fin P.m ⊕ Fin n)) ⊆
          {Sum.inl q, Sum.inl (P.next q), c} := by intro x hx; simp at hx ⊢; tauto
      exact D.injOn_cell hc (cell_mono hsub hr) (cell_mono hsub hq) he
    · obtain ⟨a1, a2⟩ := D.edge_coords hq
      obtain ⟨b1, b2⟩ := D.edge_coords hr
      -- both points are the common end
      have vert : ∀ {q : Fin P.m} {t : Fin P.m ⊕ Fin n → ℝ},
          t ∈ cell {Sum.inl q, Sum.inl (P.next q)} →
          (t (Sum.inl q) = 0 → t = vx (Sum.inl (P.next q))) ∧
          (t (Sum.inl (P.next q)) = 0 → t = vx (Sum.inl q)) := by
        intro q t ht
        have h1 := (D.edge_coords ht).1
        have hne : (Sum.inl q : Fin P.m ⊕ Fin n) ≠ Sum.inl (P.next q) := fun h =>
          P.next_ne q (Sum.inl_injective h).symm
        constructor
        · intro h0
          funext v
          by_cases hv : v = Sum.inl (P.next q)
          · rw [hv, vx_self]; linarith
          · rw [vx_ne hv]
            by_cases hv' : v = Sum.inl q
            · rw [hv', h0]
            · exact ht.2.2 v (by simp [hv, hv'])
        · intro h0
          funext v
          by_cases hv : v = Sum.inl q
          · rw [hv, vx_self]; linarith
          · rw [vx_ne hv]
            by_cases hv' : v = Sum.inl (P.next q)
            · rw [hv', h0]
            · exact ht.2.2 v (by simp [hv, hv'])
      rcases P.edges_meet hqr (hq.1 _) (hq.1 _) a1 (hr.1 _) (hr.1 _) b1
        (a2.symm.trans (he.symm.trans b2)) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [(vert hq).1 h2, (vert hr).2 h3, h1]
      · rw [(vert hq).2 h2, (vert hr).1 h3, h1]

/-- The simplexwise affine map is a bijection onto the polygon. -/
theorem bijOn : BijOn (plMap f) (underlyingSpace K) P.carrier := by
  refine ⟨fun t ht => D.plMap_mem ht, D.injOn, ?_⟩
  have h1 : IsClosed (plMap f '' underlyingSpace K) :=
    ((isCompact_underlyingSpace K).image (continuous_plMap f)).isClosed
  have h2 : closure (interior P.carrier) ⊆ plMap f '' underlyingSpace K :=
    closure_minimal (fun p hp => D.surjOn_interior hp) h1
  rwa [P.convex.closure_interior_eq_closure_of_nonempty_interior P.interior_nonempty,
    P.isCompact.isClosed.closure_eq] at h2

/-- The simplexwise affine map as a homeomorphism onto the polygon. -/
theorem exists_homeo :
    ∃ h : ↥(underlyingSpace K) ≃ₜ ↥P.carrier, ∀ t, (h t : Plane) = plMap f t := by
  have : CompactSpace ↥(underlyingSpace K) :=
    isCompact_iff_compactSpace.mp (isCompact_underlyingSpace K)
  have hc : Continuous (D.bijOn.equiv _) :=
    Continuous.subtype_mk ((continuous_plMap f).comp continuous_subtype_val) _
  exact ⟨hc.homeoOfEquivCompactToT2, fun t => rfl⟩

/-- The underlying space is a disk, with the boundary edges on the unit circle. -/
theorem exists_disk : ∃ h : ↥(underlyingSpace K) ≃ₜ ↥(Metric.closedBall (0 : Plane) 1),
    ∀ t, ‖(h t : Plane)‖ = 1 ↔
      ∃ q : Fin P.m, ∀ v, v ≠ Sum.inl q → v ≠ Sum.inl (P.next q) → t.val v = 0 := by
  obtain ⟨h, hh⟩ := D.exists_homeo
  obtain ⟨e, e1, e2, e3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := P.carrier) P.convex P.interior_nonempty P.isCompact.isBounded
  rw [P.isCompact.isClosed.closure_eq] at e2
  refine ⟨h.trans ((e.image P.carrier).trans (Homeomorph.setCongr e2)), fun t => ?_⟩
  change ‖e (h t)‖ = 1 ↔ _
  have hf : ‖e (h t)‖ = 1 ↔ (h t : Plane) ∈ frontier P.carrier := by
    rw [← mem_sphere_zero_iff_norm, ← e3]
    exact e.injective.mem_set_image
  rw [hf, P.isCompact.isClosed.frontier_eq, mem_sdiff, and_iff_right (h t).2, hh t,
    D.mem_interior_iff t.2]
  refine exists_congr fun q => ⟨fun h v h1 h2 => h.2.2 v (by simp [h1, h2]), fun h =>
    ⟨t.2.1, t.2.2.1, fun v hv => ?_⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  exact h v hv.1 hv.2

end OrientedDrawing

end LinearConstraintsConnectedFibresAllDrawings
