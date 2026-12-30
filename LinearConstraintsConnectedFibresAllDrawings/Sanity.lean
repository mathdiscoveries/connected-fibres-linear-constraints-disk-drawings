/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Main
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.SwapVar
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Use
public import Mathlib.Tactic.WLOG

/-!
# Tests of the definitions

The tests use the unit square, a triangulation of it with two interior vertices and no dividing
edge, and one of its drawings. For each definition one theorem shows a case where it holds, or its
value, and another a case where it fails, or a value it does not have. Section 10 gives values for
all variables and hypotheses of the main theorem, and for the hypotheses inside its Parts 2, 3
and 5.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings.Sanity

open LinearConstraintsConnectedFibresAllDrawings

/-! ## 1. The unit square -/

theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

theorem inner_plane (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The corners of the unit square, counterclockwise from the origin. -/
def corner : Fin 4 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

/-- The unit square, without marks. -/
def square : MarkedConvexPolygon where
  m := 4
  three_le := by norm_num
  p := corner
  p_injective := by
    intro i j h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    fin_cases i <;> fin_cases j <;> simp_all [corner]
  counterclockwise := by
    intro i j l hij hjl
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [corner, signedArea]
  not_collinear := ⟨0, 1, 2, by simp [corner, signedArea]⟩

theorem square_carrier (p : Plane) :
    p ∈ square.carrier ↔ (0 ≤ p 0 ∧ p 0 ≤ 1) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1) := by
  constructor
  · intro hp
    have hc : Convex ℝ {p : Plane | (0 ≤ p 0 ∧ p 0 ≤ 1) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1)} := by
      intro x hx y hy a b ha hb hab
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hy
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩ <;> nlinarith
    refine convexHull_min ?_ hc hp
    rintro _ ⟨i, rfl⟩
    change Fin 4 at i
    fin_cases i <;> simp [square, corner]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hv : ∀ i : Fin 4, corner i ∈ square.carrier :=
      fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    have hc : Convex ℝ square.carrier := convex_convexHull ℝ _
    have hs := hc.sum_mem (t := Finset.univ)
      (w := ![(1 - p 0) * (1 - p 1), p 0 * (1 - p 1), p 0 * p 1, (1 - p 0) * p 1]) (z := corner)
      (by
        intro i _
        fin_cases i <;> simp <;> apply mul_nonneg <;> linarith)
      (by simp [Fin.sum_univ_four]; ring) (fun i _ => hv i)
    convert hs using 1
    apply plane_ext <;> simp [Fin.sum_univ_four, corner] <;> ring

theorem square_interior (p : Plane) :
    p ∈ interior square.carrier ↔ (0 < p 0 ∧ p 0 < 1) ∧ (0 < p 1 ∧ p 1 < 1) := by
  have h : square.carrier =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹'
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) := by
    ext q
    rw [square_carrier]
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
      Set.mem_Icc]
    rfl
  rw [h, ← Homeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
    interior_Icc, Set.mem_Ioo]
  rfl

/-! ## 2. Building a triangulated disk from one straight-line drawing -/

theorem isCompact_underlyingSpace {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) :
    IsCompact (underlyingSpace K) := by
  have hcl : IsClosed (underlyingSpace K) := by
    have h : underlyingSpace K = {t | ∀ v, 0 ≤ t v} ∩ {t | ∑ v, t v = 1} ∩
        ⋃ f ∈ K.faces, {t | ∀ v, v ∉ f → t v = 0} := by
      ext t; simp [underlyingSpace, and_assoc]
    rw [h]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun f _ => ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  refine (isCompact_univ_pi (s := fun _ : V => Set.Icc (0 : ℝ) 1)
    fun _ => isCompact_Icc).of_isClosed_subset hcl ?_
  rintro t ⟨h0, h1, -⟩ v -
  exact ⟨h0 v, h1 ▸ Finset.single_le_sum (fun w _ => h0 w) (Finset.mem_univ v)⟩

/-- A simplexwise affine map that is a bijection of `|K|` onto a set `C` is a homeomorphism onto
it. -/
theorem exists_homeomorph {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (pos : V → Plane) (C : Set Plane)
    (hb : Set.BijOn (fun t : V → ℝ => ∑ v, t v • pos v) (underlyingSpace K) C) :
    ∃ h : ↥(underlyingSpace K) ≃ₜ ↥C, ∀ t, (h t : Plane) = ∑ v, t.val v • pos v := by
  have : CompactSpace ↥(underlyingSpace K) :=
    isCompact_iff_compactSpace.mp (isCompact_underlyingSpace K)
  have hc : Continuous (hb.equiv _) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  exact ⟨hc.homeoOfEquivCompactToT2, fun t => rfl⟩

theorem exists_disk_homeomorph {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (pos : V → Plane)
    (hb : Set.BijOn (fun t : V → ℝ => ∑ v, t v • pos v) (underlyingSpace K) square.carrier) :
    ∃ h : ↥(underlyingSpace K) ≃ₜ ↥(Metric.closedBall (0 : Plane) 1),
      ∀ t, ‖(h t : Plane)‖ = 1 ↔ ∑ v, t.val v • pos v ∉ interior square.carrier := by
  obtain ⟨h, hh⟩ := exists_homeomorph K pos _ hb
  have hcomp : IsCompact square.carrier := (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hint : (interior square.carrier).Nonempty :=
    ⟨!₂[1 / 2, 1 / 2], (square_interior _).2 (by norm_num)⟩
  obtain ⟨e, e1, e2, e3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := square.carrier) (convex_convexHull ℝ (Set.range square.p)) hint hcomp.isBounded
  rw [hcomp.isClosed.closure_eq] at e2
  refine ⟨h.trans ((e.image square.carrier).trans (Homeomorph.setCongr e2)), fun t => ?_⟩
  change ‖e (h t)‖ = 1 ↔ _
  rw [← hh t]
  have hf : ‖e (h t)‖ = 1 ↔ (h t : Plane) ∈ frontier square.carrier := by
    rw [← mem_sphere_zero_iff_norm, ← e3]
    exact e.injective.mem_set_image
  rw [hf, hcomp.isClosed.frontier_eq]
  exact ⟨fun h' => h'.2, fun h' => ⟨(h t).2, h'⟩⟩

/-- The simplicial complex on `V` whose maximal faces are among the members of `F`, a list of sets
that covers `V`. -/
def complexOf {V : Type} [DecidableEq V] (F : Finset (Finset V)) (hF : ∀ v, ∃ f ∈ F, v ∈ f) :
    AbstractSimplicialComplex V where
  faces := {f | f.Nonempty ∧ ∃ g ∈ F, f ⊆ g}
  isRelLowerSet_faces := by
    rintro f ⟨hf, g, hg, hfg⟩
    exact ⟨hf, fun e he hne => ⟨hne, g, hg, he.trans hfg⟩⟩
  singleton_mem := fun v => by
    obtain ⟨f, hf, hv⟩ := hF v
    exact ⟨Finset.singleton_nonempty v, f, hf, Finset.singleton_subset_iff.2 hv⟩

theorem mem_underlyingSpace_complexOf {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (hF : ∀ v, ∃ f ∈ F, v ∈ f) (hne : ∀ f ∈ F, f.Nonempty) (t : V → ℝ) :
    t ∈ underlyingSpace (complexOf F hF) ↔
      (∀ v, 0 ≤ t v) ∧ ∑ v, t v = 1 ∧ ∃ f ∈ F, ∀ v, v ∉ f → t v = 0 := by
  constructor
  · rintro ⟨h0, h1, f, ⟨-, g, hg, hfg⟩, ht⟩
    exact ⟨h0, h1, g, hg, fun v hv => ht v fun h => hv (hfg h)⟩
  · rintro ⟨h0, h1, f, hf, ht⟩
    exact ⟨h0, h1, f, ⟨hne f hf, f, hf, subset_rfl⟩, ht⟩

/-! ## 3. A triangulated square with two interior vertices and no dividing edge -/

/-- The six triangles. The numbers `0, 1, 2, 3` on the left are the corners, and `0, 1` on the
right are the two interior vertices. -/
def sixTriangles : Finset (Finset (Fin 4 ⊕ Fin 2)) :=
  {{.inl 0, .inl 1, .inr 0}, {.inl 1, .inr 1, .inr 0}, {.inl 1, .inl 2, .inr 1},
    {.inl 2, .inr 0, .inr 1}, {.inl 2, .inl 3, .inr 0}, {.inl 3, .inl 0, .inr 0}}

/-- The complex with these triangles. -/
def sixComplex : AbstractSimplicialComplex (Fin 4 ⊕ Fin 2) :=
  complexOf sixTriangles (by decide)

/-- The two interior points `(1/4, 1/2)` and `(3/4, 1/2)`. -/
def twoPoints : Fin 2 → Plane := ![!₂[1 / 4, 1 / 2], !₂[3 / 4, 1 / 2]]

theorem mem_sixComplex (t : Fin 4 ⊕ Fin 2 → ℝ) : t ∈ underlyingSpace sixComplex ↔
    ((0 ≤ t (.inl 0) ∧ 0 ≤ t (.inl 1) ∧ 0 ≤ t (.inl 2) ∧ 0 ≤ t (.inl 3)) ∧
      0 ≤ t (.inr 0) ∧ 0 ≤ t (.inr 1)) ∧
    t (.inl 0) + t (.inl 1) + t (.inl 2) + t (.inl 3) + (t (.inr 0) + t (.inr 1)) = 1 ∧
    ((t (.inl 2) = 0 ∧ t (.inl 3) = 0 ∧ t (.inr 1) = 0) ∨
      (t (.inl 0) = 0 ∧ t (.inl 2) = 0 ∧ t (.inl 3) = 0) ∨
      (t (.inl 0) = 0 ∧ t (.inl 3) = 0 ∧ t (.inr 0) = 0) ∨
      (t (.inl 0) = 0 ∧ t (.inl 1) = 0 ∧ t (.inl 3) = 0) ∨
      (t (.inl 0) = 0 ∧ t (.inl 1) = 0 ∧ t (.inr 1) = 0) ∨
      (t (.inl 1) = 0 ∧ t (.inl 2) = 0 ∧ t (.inr 1) = 0)) := by
  rw [sixComplex, mem_underlyingSpace_complexOf _ _ (by decide)]
  simp [sixTriangles, Fin.forall_fin_succ, Fin.sum_univ_four, Fin.sum_univ_two, and_assoc]

private theorem six_sum (t : Fin 4 ⊕ Fin 2 → ℝ) :
    (∑ v, t v • Sum.elim corner twoPoints v) 0 =
      t (.inl 1) + t (.inl 2) + t (.inr 0) / 4 + 3 * t (.inr 1) / 4 ∧
    (∑ v, t v • Sum.elim corner twoPoints v) 1 =
      t (.inl 2) + t (.inl 3) + t (.inr 0) / 2 + t (.inr 1) / 2 := by
  constructor <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two, corner, twoPoints] <;> ring

/-- The barycentric coordinates in one of the six triangles are determined by the point. -/
private theorem six_unique {a b c d e f a' b' c' d' e' f' : ℝ}
    (h1 : 0 ≤ a) (h2 : 0 ≤ b) (h3 : 0 ≤ c) (h4 : 0 ≤ d) (h5 : 0 ≤ e) (h6 : 0 ≤ f)
    (k1 : 0 ≤ a') (k2 : 0 ≤ b') (k3 : 0 ≤ c') (k4 : 0 ≤ d') (k5 : 0 ≤ e') (k6 : 0 ≤ f')
    (hs : a + b + c + d + (e + f) = 1) (ks : a' + b' + c' + d' + (e' + f') = 1)
    (e0 : b + c + e / 4 + 3 * f / 4 = b' + c' + e' / 4 + 3 * f' / 4)
    (e1 : c + d + e / 2 + f / 2 = c' + d' + e' / 2 + f' / 2)
    (hc : (c = 0 ∧ d = 0 ∧ f = 0) ∨ (a = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ d = 0 ∧ e = 0) ∨
      (a = 0 ∧ b = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ f = 0) ∨ (b = 0 ∧ c = 0 ∧ f = 0))
    (kc : (c' = 0 ∧ d' = 0 ∧ f' = 0) ∨ (a' = 0 ∧ c' = 0 ∧ d' = 0) ∨ (a' = 0 ∧ d' = 0 ∧ e' = 0) ∨
      (a' = 0 ∧ b' = 0 ∧ d' = 0) ∨ (a' = 0 ∧ b' = 0 ∧ f' = 0) ∨ (b' = 0 ∧ c' = 0 ∧ f' = 0)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases kc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  grind

theorem six_bijOn : Set.BijOn (fun t : Fin 4 ⊕ Fin 2 → ℝ => ∑ v, t v • Sum.elim corner twoPoints v)
    (underlyingSpace sixComplex) square.carrier := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, hs, -⟩ := (mem_sixComplex t).1 ht
    rw [square_carrier]
    simp only [(six_sum t).1, (six_sum t).2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro t ht t' ht' h
    have e0 : _ = _ := congrArg (fun p : Plane => p 0) h
    have e1 : _ = _ := congrArg (fun p : Plane => p 1) h
    simp only [(six_sum t).1, (six_sum t').1] at e0
    simp only [(six_sum t).2, (six_sum t').2] at e1
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, hs, hc⟩ := (mem_sixComplex t).1 ht
    obtain ⟨⟨⟨k1, k2, k3, k4⟩, k5, k6⟩, ks, kc⟩ := (mem_sixComplex t').1 ht'
    have key := six_unique h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6 hs ks e0 e1 hc kc
    obtain ⟨a, b, c, d, e, f⟩ := key
    ext v
    rcases v with v | v <;> fin_cases v <;> assumption
  · intro p hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (square_carrier p).1 hp
    have build : ∀ a b c d e f : ℝ, Sum.elim ![a, b, c, d] ![e, f] ∈ underlyingSpace sixComplex →
        b + c + e / 4 + 3 * f / 4 = p 0 → c + d + e / 2 + f / 2 = p 1 →
        p ∈ (fun t : Fin 4 ⊕ Fin 2 → ℝ => ∑ v, t v • Sum.elim corner twoPoints v) ''
          underlyingSpace sixComplex := by
      intro a b c d e f hm h0 h1
      refine ⟨_, hm, plane_ext ?_ ?_⟩
      · rw [(six_sum _).1]; simpa using h0
      · rw [(six_sum _).2]; simpa using h1
    generalize p 0 = x at *
    generalize p 1 = y at *
    by_cases c1 : y ≤ 1 / 2
    · by_cases c2 : y ≤ 2 * x
      · by_cases c3 : 2 * x + 3 * y ≤ 2
        · refine build (1 - x - 3 * y / 2) (x - y / 2) 0 0 (2 * y) 0 ?_ (by ring) (by ring)
          rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
        · by_cases c4 : 2 * x + y ≤ 2
          · refine build 0 (1 - 2 * y) 0 0 (2 - 2 * x - y) (2 * x - 2 + 3 * y) ?_ (by ring)
              (by ring)
            rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
            refine ⟨?_, ?_, ?_⟩ <;> linarith
          · refine build 0 (2 * x - 1 - y) (y - 2 * (1 - x)) 0 0 (4 * (1 - x)) ?_ (by ring)
              (by ring)
            rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
            refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
      · refine build (1 - 2 * x - y) 0 0 (y - 2 * x) (4 * x) 0 ?_ (by ring) (by ring)
        rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
    · by_cases c2 : 2 * x ≤ 1 - y
      · refine build (1 - 2 * x - y) 0 0 (y - 2 * x) (4 * x) 0 ?_ (by ring) (by ring)
        rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
      · by_cases c3 : 2 * x ≤ 3 * y - 1
        · refine build 0 0 (x - (1 - y) / 2) (3 * y / 2 - 1 / 2 - x) (2 * (1 - y)) 0 ?_ (by ring)
            (by ring)
          rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
        · by_cases c4 : 2 * x ≤ 1 + y
          · refine build 0 0 (2 * y - 1) 0 (1 - 2 * x + y) (2 * x - 3 * y + 1) ?_ (by ring)
              (by ring)
            rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
            refine ⟨?_, ?_, ?_⟩ <;> linarith
          · refine build 0 (2 * x - 1 - y) (y - 2 * (1 - x)) 0 0 (4 * (1 - x)) ?_ (by ring)
              (by ring)
            rw [mem_sixComplex]; simp; constructor <;> [skip; ring]
            refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- The successor on the four corners. -/
def nextCorner : Fin 4 → Fin 4 := ![1, 2, 3, 0]

theorem square_next (q : Fin 4) : MarkedConvexPolygon.next square q = nextCorner q := by
  fin_cases q <;> rfl

theorem six_boundary (t : Fin 4 ⊕ Fin 2 → ℝ) (ht : t ∈ underlyingSpace sixComplex) :
    (∑ v, t v • Sum.elim corner twoPoints v) ∉ interior square.carrier ↔
      ∃ q : Fin 4, ∀ v, v ≠ Sum.inl q → v ≠ Sum.inl (nextCorner q) → t v = 0 := by
  obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, hs, -⟩ := (mem_sixComplex t).1 ht
  rw [square_interior, (six_sum t).1, (six_sum t).2]
  constructor
  · intro h
    by_cases a0 : t (.inl 1) + t (.inl 2) + t (.inr 0) / 4 + 3 * t (.inr 1) / 4 ≤ 0
    · have key : ∀ v : Fin 4 ⊕ Fin 2, v ≠ Sum.inl 3 → v ≠ Sum.inl 0 → t v = 0 := by
        rintro (v | v) <;> fin_cases v <;> simp <;> linarith
      exact ⟨3, key⟩
    by_cases a1 : 1 ≤ t (.inl 1) + t (.inl 2) + t (.inr 0) / 4 + 3 * t (.inr 1) / 4
    · have key : ∀ v : Fin 4 ⊕ Fin 2, v ≠ Sum.inl 1 → v ≠ Sum.inl 2 → t v = 0 := by
        rintro (v | v) <;> fin_cases v <;> simp <;> linarith
      exact ⟨1, key⟩
    by_cases b0 : t (.inl 2) + t (.inl 3) + t (.inr 0) / 2 + t (.inr 1) / 2 ≤ 0
    · have key : ∀ v : Fin 4 ⊕ Fin 2, v ≠ Sum.inl 0 → v ≠ Sum.inl 1 → t v = 0 := by
        rintro (v | v) <;> fin_cases v <;> simp <;> linarith
      exact ⟨0, key⟩
    by_cases b1 : 1 ≤ t (.inl 2) + t (.inl 3) + t (.inr 0) / 2 + t (.inr 1) / 2
    · have key : ∀ v : Fin 4 ⊕ Fin 2, v ≠ Sum.inl 2 → v ≠ Sum.inl 3 → t v = 0 := by
        rintro (v | v) <;> fin_cases v <;> simp <;> linarith
      exact ⟨2, key⟩
    push Not at a0 a1 b0 b1
    exact absurd ⟨⟨a0, a1⟩, b0, b1⟩ h
  · rintro ⟨q, hq⟩ ⟨⟨a0, a1⟩, b0, b1⟩
    have hu := hq (.inr 0) (by simp) (by simp)
    have hw := hq (.inr 1) (by simp) (by simp)
    fin_cases q <;> simp only [nextCorner] at hq
    · have c := hq (.inl 2) (by simp) (by simp)
      have d := hq (.inl 3) (by simp) (by simp)
      linarith
    · have c := hq (.inl 0) (by simp) (by simp)
      have d := hq (.inl 3) (by simp) (by simp)
      linarith
    · have c := hq (.inl 0) (by simp) (by simp)
      have d := hq (.inl 1) (by simp) (by simp)
      linarith
    · have c := hq (.inl 1) (by simp) (by simp)
      have d := hq (.inl 2) (by simp) (by simp)
      linarith

/-- The triangulated disk with these six triangles, whose boundary is the unit square. -/
def sixDisk : TriangulatedDisk square where
  n := 2
  complex := sixComplex
  boundary_edge := by
    have key : ∀ q : Fin 4, ∃ f ∈ sixTriangles,
        ({Sum.inl q, Sum.inl (nextCorner q)} : Finset (Fin 4 ⊕ Fin 2)) ⊆ f := by decide
    intro q
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    rw [square_next q]
    exact key q
  isDisk := by
    obtain ⟨h, hh⟩ := exists_disk_homeomorph sixComplex (Sum.elim corner twoPoints) six_bijOn
    refine ⟨h, fun t => (hh t).trans ((six_boundary t.val t.2).trans ?_)⟩
    refine exists_congr fun q : Fin 4 => ?_
    rw [square_next q]
    rfl

/-- The six triangles have no dividing edge: neither diagonal of the square is an edge. -/
theorem sixDisk_noDividingEdge : NoDividingEdge sixDisk := by
  have key : ∀ q r : Fin 4, q ≠ r →
      (∃ f ∈ sixTriangles, ({Sum.inl q, Sum.inl r} : Finset (Fin 4 ⊕ Fin 2)) ⊆ f) →
        r = nextCorner q ∨ q = nextCorner r := by
    decide
  intro q r hqr h
  rw [square_next q, square_next r]
  exact key q r hqr h.2

theorem twoPoints_mem : twoPoints ∈ drawingSpace sixDisk := by
  refine ⟨?_, exists_homeomorph sixComplex (Sum.elim corner twoPoints) _ six_bijOn⟩
  intro i
  rw [square_interior]
  change Fin 2 at i
  fin_cases i <;> norm_num [twoPoints]

/-- A drawing of `sixDisk`, with the interior vertices at `(1/4, 1/2)` and `(3/4, 1/2)`. -/
def sixDrawing : ↥(drawingSpace sixDisk) := ⟨twoPoints, twoPoints_mem⟩

/-- `sixDisk` with both interior vertices distinguished. -/
def sixPair : AdmissiblePair square 2 where
  T := sixDisk
  noDividingEdge := sixDisk_noDividingEdge
  v := id
  v_injective := Function.injective_id

/-- `sixDisk` with the first interior vertex distinguished. -/
def sixPairOne : AdmissiblePair square 1 where
  T := sixDisk
  noDividingEdge := sixDisk_noDividingEdge
  v := fun _ => (0 : Fin 2)
  v_injective := Function.injective_of_subsingleton _

/-- The guide path of one step from the corner `(0,0)` to the first interior vertex. -/
def sixGuide : GuidePath sixPair 0 1 where
  M := 1
  one_le := le_rfl
  g := ![Sum.inl (0 : Fin 4), Sum.inr (0 : Fin 2)]
  step_ne := by intro q; fin_cases q; simp
  step_edge := by
    have key : ∃ f ∈ sixTriangles, ({Sum.inl 0, Sum.inr 0} : Finset (Fin 4 ⊕ Fin 2)) ⊆ f := by
      decide
    intro q
    fin_cases q
    exact ⟨Finset.insert_nonempty _ _, key⟩
  start := (0 : Fin 4)
  g_zero := rfl
  g_last := rfl
  avoids := by
    have key : ∀ q : Fin 2, (![Sum.inl (0 : Fin 4), Sum.inr (0 : Fin 2)] : Fin 2 → _) q ≠
      Sum.inr (1 : Fin 2) := by decide
    exact key

/-! ## 4. The square cut along a diagonal -/

/-- The two triangles on either side of the diagonal from `(0,0)` to `(1,1)`. -/
def diagonalTriangles : Finset (Finset (Fin 4 ⊕ Fin 0)) :=
  {{.inl 0, .inl 1, .inl 2}, {.inl 2, .inl 3, .inl 0}}

/-- The complex with these two triangles. -/
def diagonalComplex : AbstractSimplicialComplex (Fin 4 ⊕ Fin 0) :=
  complexOf diagonalTriangles (by decide)

theorem mem_diagonalComplex (t : Fin 4 ⊕ Fin 0 → ℝ) : t ∈ underlyingSpace diagonalComplex ↔
    (0 ≤ t (.inl 0) ∧ 0 ≤ t (.inl 1) ∧ 0 ≤ t (.inl 2) ∧ 0 ≤ t (.inl 3)) ∧
    t (.inl 0) + t (.inl 1) + t (.inl 2) + t (.inl 3) = 1 ∧
    (t (.inl 3) = 0 ∨ t (.inl 1) = 0) := by
  rw [diagonalComplex, mem_underlyingSpace_complexOf _ _ (by decide)]
  simp [diagonalTriangles, Fin.forall_fin_succ, Fin.sum_univ_four]

private theorem diagonal_sum (t : Fin 4 ⊕ Fin 0 → ℝ) :
    (∑ v, t v • Sum.elim corner (fun i => i.elim0) v) 0 = t (.inl 1) + t (.inl 2) ∧
    (∑ v, t v • Sum.elim corner (fun i => i.elim0) v) 1 = t (.inl 2) + t (.inl 3) := by
  constructor <;> simp [Fintype.sum_sum_type, Fin.sum_univ_four, corner]

theorem diagonal_bijOn : Set.BijOn
    (fun t : Fin 4 ⊕ Fin 0 → ℝ => ∑ v, t v • Sum.elim corner (fun i => i.elim0) v)
    (underlyingSpace diagonalComplex) square.carrier := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨h1, h2, h3, h4⟩, hs, -⟩ := (mem_diagonalComplex t).1 ht
    rw [square_carrier]
    simp only [(diagonal_sum t).1, (diagonal_sum t).2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro t ht t' ht' h
    have e0 : _ = _ := congrArg (fun p : Plane => p 0) h
    have e1 : _ = _ := congrArg (fun p : Plane => p 1) h
    simp only [(diagonal_sum t).1, (diagonal_sum t').1] at e0
    simp only [(diagonal_sum t).2, (diagonal_sum t').2] at e1
    obtain ⟨⟨h1, h2, h3, h4⟩, hs, hc⟩ := (mem_diagonalComplex t).1 ht
    obtain ⟨⟨k1, k2, k3, k4⟩, ks, kc⟩ := (mem_diagonalComplex t').1 ht'
    ext v
    rcases v with v | v
    · fin_cases v <;> rcases hc with a | a <;> rcases kc with a' | a' <;> dsimp only <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · exact v.elim0
  · intro p hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (square_carrier p).1 hp
    by_cases c : p 1 ≤ p 0
    · refine ⟨Sum.elim ![1 - p 0, p 0 - p 1, p 1, 0] (fun i => i.elim0), ?_, plane_ext ?_ ?_⟩
      · rw [mem_diagonalComplex]; simp [h2, h3, c]
      · rw [(diagonal_sum _).1]; simp
      · rw [(diagonal_sum _).2]; simp
    · refine ⟨Sum.elim ![1 - p 1, 0, p 0, p 1 - p 0] (fun i => i.elim0), ?_, plane_ext ?_ ?_⟩
      · rw [mem_diagonalComplex]; simp [h1, h4, (not_le.1 c).le]
      · rw [(diagonal_sum _).1]; simp
      · rw [(diagonal_sum _).2]; simp

theorem diagonal_boundary (t : Fin 4 ⊕ Fin 0 → ℝ) (ht : t ∈ underlyingSpace diagonalComplex) :
    (∑ v, t v • Sum.elim corner (fun i => i.elim0) v) ∉ interior square.carrier ↔
      ∃ q : Fin 4, ∀ v, v ≠ Sum.inl q → v ≠ Sum.inl (nextCorner q) → t v = 0 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hs, hc⟩ := (mem_diagonalComplex t).1 ht
  rw [square_interior, (diagonal_sum t).1, (diagonal_sum t).2]
  constructor
  · intro h
    by_cases a0 : t (.inl 1) + t (.inl 2) ≤ 0
    · have key : ∀ v : Fin 4 ⊕ Fin 0, v ≠ Sum.inl 3 → v ≠ Sum.inl 0 → t v = 0 := by
        rintro (v | v)
        · fin_cases v <;> simp <;> linarith
        · exact v.elim0
      exact ⟨3, key⟩
    by_cases a1 : 1 ≤ t (.inl 1) + t (.inl 2)
    · have key : ∀ v : Fin 4 ⊕ Fin 0, v ≠ Sum.inl 1 → v ≠ Sum.inl 2 → t v = 0 := by
        rintro (v | v)
        · fin_cases v <;> simp <;> linarith
        · exact v.elim0
      exact ⟨1, key⟩
    by_cases b0 : t (.inl 2) + t (.inl 3) ≤ 0
    · have key : ∀ v : Fin 4 ⊕ Fin 0, v ≠ Sum.inl 0 → v ≠ Sum.inl 1 → t v = 0 := by
        rintro (v | v)
        · fin_cases v <;> simp <;> linarith
        · exact v.elim0
      exact ⟨0, key⟩
    by_cases b1 : 1 ≤ t (.inl 2) + t (.inl 3)
    · have key : ∀ v : Fin 4 ⊕ Fin 0, v ≠ Sum.inl 2 → v ≠ Sum.inl 3 → t v = 0 := by
        rintro (v | v)
        · fin_cases v <;> simp <;> linarith
        · exact v.elim0
      exact ⟨2, key⟩
    push Not at a0 a1 b0 b1
    exact absurd ⟨⟨a0, a1⟩, b0, b1⟩ h
  · rintro ⟨q, hq⟩ ⟨⟨a0, a1⟩, b0, b1⟩
    fin_cases q <;> simp only [nextCorner] at hq
    · have c := hq (.inl 2) (by simp) (by simp)
      have d := hq (.inl 3) (by simp) (by simp)
      linarith
    · have c := hq (.inl 0) (by simp) (by simp)
      have d := hq (.inl 3) (by simp) (by simp)
      linarith
    · have c := hq (.inl 0) (by simp) (by simp)
      have d := hq (.inl 1) (by simp) (by simp)
      linarith
    · have c := hq (.inl 1) (by simp) (by simp)
      have d := hq (.inl 2) (by simp) (by simp)
      linarith

/-- The triangulated disk with these two triangles. It has no interior vertex. -/
def diagonalDisk : TriangulatedDisk square where
  n := 0
  complex := diagonalComplex
  boundary_edge := by
    have key : ∀ q : Fin 4, ∃ f ∈ diagonalTriangles,
        ({Sum.inl q, Sum.inl (nextCorner q)} : Finset (Fin 4 ⊕ Fin 0)) ⊆ f := by decide
    intro q
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    rw [square_next q]
    exact key q
  isDisk := by
    obtain ⟨h, hh⟩ := exists_disk_homeomorph diagonalComplex _ diagonal_bijOn
    refine ⟨h, fun t => (hh t).trans ((diagonal_boundary t.val t.2).trans ?_)⟩
    refine exists_congr fun q : Fin 4 => ?_
    rw [square_next q]
    rfl

/-! ## 5. Tests for the polygon and its faces -/

theorem signedArea_counterclockwise :
    signedArea !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1] = 1 := by
  simp [signedArea]

theorem signedArea_clockwise :
    signedArea !₂[(0 : ℝ), 0] !₂[(0 : ℝ), 1] !₂[(1 : ℝ), 0] ≠ 1 := by
  norm_num [signedArea]

/-- The triangle with corners `(0,0)`, `(2,0)`, `(0,1)` and the mark `(1,0)`. -/
def markedTriangle : MarkedConvexPolygon where
  m := 4
  three_le := by norm_num
  p := ![!₂[0, 0], !₂[1, 0], !₂[2, 0], !₂[0, 1]]
  p_injective := by
    intro i j h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    fin_cases i <;> fin_cases j <;> simp_all
  counterclockwise := by
    intro i j l hij hjl
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [signedArea]
  not_collinear := ⟨0, 1, 3, by simp [signedArea]⟩

/-- Marks are allowed: a listed point can lie between two others on a side. -/
theorem polygon_with_mark : ∃ P : MarkedConvexPolygon, ∃ i j l : Fin P.m,
    P.p j = (1 / 2 : ℝ) • P.p i + (1 / 2 : ℝ) • P.p l ∧ i ≠ j ∧ j ≠ l := by
  refine ⟨markedTriangle, (0 : Fin 4), (1 : Fin 4), (2 : Fin 4), ?_, ?_, ?_⟩
  · apply plane_ext <;> simp [markedTriangle]
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (1 : Fin 4) ≠ 2)

/-- A mark listed out of order is refused. -/
theorem not_polygon_of_wrong_order : ¬ ∃ P : MarkedConvexPolygon, ∃ h : P.m = 4,
    ∀ q : Fin 4, P.p (Fin.cast h.symm q) =
      (![!₂[0, 0], !₂[2, 0], !₂[1, 0], !₂[0, 1]] : Fin 4 → Plane) q := by
  rintro ⟨P, h, hp⟩
  have h1 := P.counterclockwise (Fin.cast h.symm 1) (Fin.cast h.symm 2) (Fin.cast h.symm 3)
    (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
  rw [hp, hp, hp] at h1
  norm_num [signedArea] at h1

/-- A point inside the hull of the others is refused. -/
theorem not_polygon_of_interior_point : ¬ ∃ P : MarkedConvexPolygon, ∃ h : P.m = 4,
    ∀ q : Fin 4, P.p (Fin.cast h.symm q) =
      (![!₂[0, 0], !₂[3, 0], !₂[0, 3], !₂[1, 1]] : Fin 4 → Plane) q := by
  rintro ⟨P, h, hp⟩
  have h1 := P.counterclockwise (Fin.cast h.symm 0) (Fin.cast h.symm 2) (Fin.cast h.symm 3)
    (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
  rw [hp, hp, hp] at h1
  norm_num [signedArea] at h1

theorem next_last : MarkedConvexPolygon.next square (3 : Fin 4) = (0 : Fin 4) := rfl

theorem next_first_ne : MarkedConvexPolygon.next square (0 : Fin 4) ≠ (2 : Fin 4) := by
  change (1 : Fin 4) ≠ 2
  decide

theorem centre_mem_carrier : !₂[(1 / 2 : ℝ), 1 / 2] ∈ MarkedConvexPolygon.carrier square :=
  (square_carrier _).2 (by norm_num)

theorem outside_not_mem_carrier : ¬ !₂[(2 : ℝ), 0] ∈ MarkedConvexPolygon.carrier square := by
  rw [square_carrier]; norm_num

/-- The right side of the square is the maximal face of `(1,0)`. -/
theorem maxFace_right (p : Plane) :
    p ∈ maxFace square !₂[1, 0] ↔ p 0 = 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  constructor
  · rintro ⟨hp, hm⟩
    have h := hm !₂[1, 0] ((square_carrier _).2 (by norm_num))
    rw [inner_plane, inner_plane] at h
    rw [square_carrier] at hp
    norm_num at h
    exact ⟨le_antisymm hp.1.2 h, hp.2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(square_carrier p).2 ⟨⟨by linarith, by linarith⟩, h1, h2⟩, fun q hq => ?_⟩
    rw [square_carrier] at hq
    rw [inner_plane, inner_plane]
    simp [h0, hq.1.2]

/-- The left side of the square is the minimal face of `(1,0)`. -/
theorem maxFace_left (p : Plane) :
    p ∈ maxFace square !₂[-1, 0] ↔ p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
  constructor
  · rintro ⟨hp, hm⟩
    have h := hm !₂[0, 0] ((square_carrier _).2 (by norm_num))
    rw [inner_plane, inner_plane] at h
    rw [square_carrier] at hp
    norm_num at h
    exact ⟨le_antisymm h hp.1.1, hp.2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(square_carrier p).2 ⟨⟨by linarith, by linarith⟩, h1, h2⟩, fun q hq => ?_⟩
    rw [square_carrier] at hq
    rw [inner_plane, inner_plane]
    simp [h0, hq.1.1]

theorem maxFace_zero (P : MarkedConvexPolygon) : maxFace P 0 = P.carrier := by
  ext p; simp [maxFace]

theorem origin_not_mem_maxFace : ¬ !₂[(0 : ℝ), 0] ∈ maxFace square !₂[1, 0] := by
  rw [maxFace_right]; norm_num

/-! ## 6. Tests for the linear constraints -/

/-- The coefficient tuples do represent the components of `L`. -/
theorem coefficientTuple_spec {k s : ℕ} (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) (a : Fin s)
    (z : Fin k → Plane) : ∑ l, inner ℝ (coefficientTuple L a l) (z l) = L z a := by
  have h : z = ∑ l, (z l 0 • (Pi.single l (EuclideanSpace.single 0 1 : Plane) : Fin k → Plane) +
      z l 1 • (Pi.single l (EuclideanSpace.single 1 1 : Plane) : Fin k → Plane)) := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1
    apply plane_ext <;> simp
  conv_rhs => rw [h]
  simp only [map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_plane]
  simp only [coefficientTuple]
  ring

/-- The difference of the first coordinates of two points, as a map to `ℝ^1`. -/
def differenceMap : (Fin 2 → Plane) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun z := fun _ => z 0 0 - z 1 0
  map_add' x y := by ext; simp; ring
  map_smul' c x := by ext; simp; ring

theorem coefficientTuple_differenceMap :
    coefficientTuple differenceMap 0 = ![!₂[1, 0], !₂[-1, 0]] := by
  ext l c
  fin_cases l <;> fin_cases c <;> simp [coefficientTuple, differenceMap]

theorem coefficientTuple_ne : coefficientTuple differenceMap 0 ≠ ![!₂[1, 0], !₂[1, 0]] := by
  rw [coefficientTuple_differenceMap]
  intro h
  have := congrArg (fun p : Plane => p 0) (congrFun h 1)
  norm_num at this

theorem mem_rowSpace_differenceMap :
    (![!₂[1, 0], !₂[-1, 0]] : Fin 2 → Plane) ∈ rowSpace differenceMap := by
  rw [← coefficientTuple_differenceMap]
  exact Submodule.subset_span ⟨0, rfl⟩

theorem not_mem_rowSpace_differenceMap :
    ¬ (![!₂[1, 0], !₂[1, 0]] : Fin 2 → Plane) ∈ rowSpace differenceMap := by
  intro h
  have hr : Set.range (coefficientTuple differenceMap) = {![!₂[1, 0], !₂[-1, 0]]} := by
    rw [Set.range_unique]
    exact congrArg _ coefficientTuple_differenceMap
  rw [rowSpace, hr, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h0 := congrArg (fun p : Plane => p 0) (congrFun hc 0)
  have h1 := congrArg (fun p : Plane => p 0) (congrFun hc 1)
  norm_num at h0 h1
  linarith

/-- For one vertex every linear map satisfies condition (c) on the square. -/
theorem commonMaxFaces_one (U : Submodule ℝ (Fin 1 → Plane)) : CommonMaxFaces square U := by
  intro u _
  refine ⟨!₂[if 0 ≤ u 0 0 then 1 else 0, if 0 ≤ u 0 1 then 1 else 0], fun l => ?_⟩
  obtain rfl : l = 0 := Subsingleton.elim _ _
  refine ⟨(square_carrier _).2 ?_, fun q hq => ?_⟩
  · constructor <;> simp <;> split_ifs <;> norm_num
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (square_carrier q).1 hq
    rw [inner_plane, inner_plane]
    simp
    split_ifs <;> nlinarith

/-- The difference of two first coordinates violates condition (c) on the square. -/
theorem not_commonMaxFaces_differenceMap : ¬ CommonMaxFaces square (rowSpace differenceMap) := by
  intro h
  obtain ⟨p, hp⟩ := h _ mem_rowSpace_differenceMap
  have h0 := ((maxFace_right p).1 (hp 0)).1
  have h1 := ((maxFace_left p).1 (hp 1)).1
  linarith

theorem linearPart_spec (X : Plane →ᵃ[ℝ] ℝ) (p q : Plane) :
    inner ℝ (linearPart X) (p - q) = X p - X q := by
  have h : X p - X q = X.linear (p - q) := by
    simpa using (X.linear_apply_vsub p q).symm
  have hd : p - q = (p - q) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (p - q) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    apply plane_ext <;> simp
  rw [h, inner_plane]
  conv_rhs => rw [hd]
  simp only [map_add, map_smul, linearPart, smul_eq_mul]
  ring

/-- The coordinate functions of the plane, as affine functions. -/
def coordinate (c : Fin 2) : Plane →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.proj c : Plane →L[ℝ] ℝ).toLinearMap.toAffineMap

theorem coordinate_apply (c : Fin 2) (p : Plane) : coordinate c p = p c := rfl

theorem linearPart_coordinate (c : Fin 2) :
    linearPart (coordinate c) = EuclideanSpace.single c 1 := by
  ext d
  fin_cases c <;> fin_cases d <;> simp [linearPart, coordinate]

theorem linearPart_ne : linearPart (coordinate 0) ≠ linearPart (coordinate 1) := by
  rw [linearPart_coordinate, linearPart_coordinate]
  intro h
  have := congrArg (fun p : Plane => p 0) h
  simp at this

theorem squareCoordinates_square : SquareCoordinates square (coordinate 0) (coordinate 1) := by
  refine ⟨fun p hp => (square_carrier p).1 hp, fun p _ q _ h => ?_, ?_⟩
  · exact plane_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨!₂[x, y], (square_carrier _).2 ?_, ?_⟩
    · exact ⟨by simpa using hx, by simpa using hy⟩
    · simp [coordinate_apply]

theorem not_squareCoordinates_repeated :
    ¬ SquareCoordinates square (coordinate 0) (coordinate 0) := by
  rintro ⟨-, -, h⟩
  obtain ⟨p, -, hp⟩ := h (show ((0 : ℝ), (1 : ℝ)) ∈ _ by norm_num)
  have h0 : p 0 = 0 := congrArg Prod.fst hp
  have h1 : p 0 = 1 := congrArg Prod.snd hp
  linarith

/-- Case (i). -/
theorem fourCases_bot (P : MarkedConvexPolygon) (k : ℕ) :
    FourCases P (⊥ : Submodule ℝ (Fin k → Plane)) :=
  Or.inl (finrank_bot ℝ _)

/-- Case (ii): the sum of the first coordinates of two points. -/
theorem fourCases_line :
    FourCases square (Submodule.span ℝ {(fun _ => !₂[1, 0] : Fin 2 → Plane)}) := by
  refine Or.inr (Or.inl ⟨finrank_span_singleton fun h => ?_, _, rfl,
    ⟨!₂[1, 0], (square_carrier _).2 (by norm_num), fun l _ => ?_⟩,
    ⟨!₂[0, 0], (square_carrier _).2 (by norm_num), fun l _ => ?_⟩⟩)
  · have := congrArg (fun p : Plane => p 0) (congrFun h 0)
    simp at this
  · exact (maxFace_right _).2 (by norm_num)
  · have h : -(!₂[1, 0] : Plane) = !₂[-1, 0] := by apply plane_ext <;> simp
    rw [h]
    exact (maxFace_left _).2 (by norm_num)

/-- Case (iii): the position of one point. -/
theorem fourCases_centre (P : MarkedConvexPolygon) :
    FourCases P (⊤ : Submodule ℝ (Fin 1 → Plane)) := by
  refine Or.inr (Or.inr (Or.inl ⟨by simp [Module.finrank_pi_fintype], fun _ => 1,
    fun _ => zero_le_one, by simp, fun u => ?_⟩))
  simp only [Submodule.mem_top, one_smul, true_iff]
  exact ⟨u 0, fun l => by rw [Subsingleton.elim l 0]⟩

/-- The tuples `(σ e_1, τ e_2)`. -/
def splitRows : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → Plane) where
  toFun c := ![!₂[c 0, 0], !₂[0, c 1]]
  map_add' x y := by ext l c; fin_cases l <;> fin_cases c <;> simp
  map_smul' r x := by ext l c; fin_cases l <;> fin_cases c <;> simp

/-- Case (iv): the first coordinate of one point and the second coordinate of another, on the
square. -/
theorem fourCases_split : FourCases square (LinearMap.range splitRows) := by
  have hi : Function.Injective splitRows := by
    intro x y h
    have h0 := congrArg (fun p : Plane => p 0) (congrFun h 0)
    have h1 := congrArg (fun p : Plane => p 1) (congrFun h 1)
    ext c
    fin_cases c
    · simpa [splitRows] using h0
    · simpa [splitRows] using h1
  refine Or.inr (Or.inr (Or.inr ⟨?_, coordinate 0, coordinate 1, squareCoordinates_square,
    ![1, 0], ![0, 1], ?_, ?_, by simp, by simp, fun u => ?_⟩))
  · rw [LinearMap.finrank_range_of_inj hi]; simp
  · intro l; fin_cases l <;> simp
  · intro l; fin_cases l <;> simp
  · rw [linearPart_coordinate, linearPart_coordinate]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c 0, c 1, fun l => ?_⟩
      fin_cases l <;> apply plane_ext <;> simp [splitRows]
    · rintro ⟨σ, τ, h⟩
      refine ⟨![σ, τ], funext fun l => ?_⟩
      rw [h l]
      fin_cases l <;> apply plane_ext <;> simp [splitRows]

/-- The space of all pairs has dimension four, so it is in none of the four cases. -/
theorem not_fourCases_top : ¬ FourCases square (⊤ : Submodule ℝ (Fin 2 → Plane)) := by
  have h : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 2 → Plane)) = 4 := by
    simp [Module.finrank_pi_fintype]
  rintro (h' | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩) <;> omega

/-! ## 7. Tests for fibrations, retractions and angles -/

theorem isHurewiczFibrationOnto_id.{u} :
    IsHurewiczFibrationOnto.{0, 0, u} (fun x : ℝ => x) Set.univ :=
  ⟨continuous_id, Set.range_id, fun _ _ F _ hF _ _ hg =>
    ⟨F, hF, fun y => (hg y).symm, fun _ => rfl⟩⟩

/-- `x ↦ max x 0` maps `ℝ` onto `[0, ∞)`, but the path `t ↦ t` in `[0, ∞)` has no continuous lift
that starts at `-1`. -/
theorem not_isHurewiczFibrationOnto_max :
    ¬ IsHurewiczFibrationOnto.{0, 0, 0} (fun x : ℝ => max x 0) (Set.Ici 0) := by
  rintro ⟨-, -, h⟩
  obtain ⟨G, hG, h0, h1⟩ := h Unit (fun y => (y.2 : ℝ)) (fun _ => -1) (by fun_prop)
    (fun y => y.2.2.1) continuous_const (fun _ => by simp)
  have hpos : ∀ t : unitInterval, 0 < (t : ℝ) → 0 ≤ G ((), t) := by
    intro t ht
    by_contra hn
    have := h1 ((), t)
    dsimp only at this
    rw [max_eq_right (not_le.1 hn).le] at this
    exact ht.ne this
  have hc : Continuous fun t : ℝ => G ((), Set.projIcc 0 1 zero_le_one t) := by fun_prop
  have hlim : Filter.Tendsto (fun t : ℝ => G ((), Set.projIcc 0 1 zero_le_one t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h3 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left _
    rwa [h3, h0 ()] at h2
  have hge : (0 : ℝ) ≤ -1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine hpos _ ?_
    rw [Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]
    exact ht.1
  linarith

theorem isStrongDeformationRetraction_line :
    IsStrongDeformationRetraction ({0} : Set ℝ) fun y => (1 - (y.2 : ℝ)) * y.1 := by
  refine ⟨by fun_prop, fun x => by simp, fun x => by simp, ?_⟩
  rintro x rfl t
  simp

/-- The homotopy that does not move does not end in `{0}`. -/
theorem not_isStrongDeformationRetraction_const :
    ¬ IsStrongDeformationRetraction ({0} : Set ℝ) fun y => y.1 := by
  rintro ⟨-, -, h, -⟩
  have := h 1
  simp at this

theorem unitVector_zero : unitVector 0 = !₂[1, 0] := by
  apply plane_ext <;> simp [unitVector]

theorem unitVector_pi : unitVector Real.pi = !₂[-1, 0] := by
  apply plane_ext <;> simp [unitVector]

theorem unitVector_ne : unitVector 0 ≠ unitVector Real.pi := by
  rw [unitVector_zero, unitVector_pi]
  intro h
  have := congrArg (fun p : Plane => p 0) h
  norm_num at this

theorem signedAngle_quarter : signedAngle !₂[1, 0] !₂[0, 1] = Real.pi / 2 := by
  have h : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
  simp [signedAngle, h]

theorem signedAngle_ne : signedAngle !₂[0, 1] !₂[1, 0] ≠ Real.pi / 2 := by
  have h : (⟨0, -1⟩ : ℂ) = -Complex.I := by apply Complex.ext <;> simp
  have h' : signedAngle !₂[0, 1] !₂[1, 0] = -(Real.pi / 2) := by
    simp [signedAngle, h]
  rw [h']
  have := Real.pi_pos
  intro h''
  linarith

/-- `argumentNear θ w` is an argument of `w`, and it lies in the open interval of length `π`
about `θ`. -/
theorem argumentNear_spec (θ : ℝ) (w : Plane) (h : 0 < inner ℝ (unitVector θ) w) :
    argumentNear θ w ∈ Set.Ioo (θ - Real.pi / 2) (θ + Real.pi / 2) ∧
      w = ‖w‖ • unitVector (argumentNear θ w) := by
  set z : ℂ := ⟨unitVector θ 0 * w 0 + unitVector θ 1 * w 1,
    unitVector θ 0 * w 1 - unitVector θ 1 * w 0⟩ with hz
  have hre : 0 < z.re := by rw [inner_plane] at h; exact h
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hre
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hn : ‖z‖ = ‖w‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [hz, unitVector, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  have hcos : ‖z‖ * Real.cos z.arg = z.re := Complex.norm_mul_cos_arg z
  have hsin : ‖z‖ * Real.sin z.arg = z.im := Complex.norm_mul_sin_arg z
  have e : argumentNear θ w = θ + z.arg := rfl
  rw [abs_lt] at harg
  refine ⟨⟨by rw [e]; linarith, by rw [e]; linarith⟩, ?_⟩
  rw [e, ← hn]
  have h1 := Real.sin_sq_add_cos_sq θ
  have r0 : z.re = Real.cos θ * w 0 + Real.sin θ * w 1 := by simp [hz, unitVector]
  have r1 : z.im = Real.cos θ * w 1 - Real.sin θ * w 0 := by simp [hz, unitVector]
  apply plane_ext
  · simp [unitVector, Real.cos_add]
    linear_combination (-Real.cos θ) * hcos + Real.sin θ * hsin - Real.cos θ * r0 +
      Real.sin θ * r1 - w 0 * h1
  · simp [unitVector, Real.sin_add]
    linear_combination (-Real.sin θ) * hcos - Real.cos θ * hsin - Real.sin θ * r0 -
      Real.cos θ * r1 - w 1 * h1

/-- The chosen branch matters: near `0` the argument of `(1,0)` is `0` and not `2π`. -/
theorem argumentNear_ne : argumentNear 0 !₂[1, 0] ≠ 2 * Real.pi := by
  have h := (argumentNear_spec 0 !₂[1, 0] (by rw [unitVector_zero, inner_plane]; simp)).1.2
  have := Real.pi_pos
  intro h'
  linarith

/-! ## 8. Tests for the triangulated disks and their drawings -/

theorem vertex_mem_underlyingSpace :
    (Sum.elim ![1, 0, 0, 0] ![0, 0] : Fin 4 ⊕ Fin 2 → ℝ) ∈ underlyingSpace sixComplex := by
  rw [mem_sixComplex]; simp

/-- The midpoint of a diagonal that is not an edge is not in the underlying space. -/
theorem diagonal_not_mem_underlyingSpace :
    ¬ (Sum.elim ![1 / 2, 0, 1 / 2, 0] ![0, 0] : Fin 4 ⊕ Fin 2 → ℝ) ∈
      underlyingSpace sixComplex := by
  rw [mem_sixComplex]; norm_num

theorem exists_triangulatedDisk :
    ∃ T : TriangulatedDisk square, T.n = 2 :=
  ⟨sixDisk, rfl⟩

/-- The boundary cycle alone is not a triangulated disk. -/
theorem not_triangulatedDisk_boundary (P : MarkedConvexPolygon) : ¬ ∃ T : TriangulatedDisk P,
    ∀ f ∈ T.complex.faces, ∃ q : Fin P.m, f ⊆ {Sum.inl q, Sum.inl (P.next q)} := by
  rintro ⟨T, hT⟩
  obtain ⟨h, hh⟩ := T.isDisk
  let t := h.symm ⟨0, by simp⟩
  obtain ⟨-, -, f, hf, ht⟩ := t.2
  obtain ⟨q, hq⟩ := hT f hf
  have h1 := (hh t).2 ⟨q, fun v hv hv' => ht v fun hvf => by
    have := hq hvf
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim hv hv'⟩
  simp [t] at h1

theorem noDividingEdge_sixDisk : NoDividingEdge sixDisk := sixDisk_noDividingEdge

theorem not_noDividingEdge_diagonalDisk : ¬ NoDividingEdge diagonalDisk := by
  intro h
  have key : ∃ f ∈ diagonalTriangles,
      ({Sum.inl 0, Sum.inl 2} : Finset (Fin 4 ⊕ Fin 0)) ⊆ f := by decide
  have h1 := h (0 : Fin 4) (2 : Fin 4) (by decide : (0 : Fin 4) ≠ 2)
    ⟨Finset.insert_nonempty _ _, key⟩
  rw [square_next 0, square_next 2] at h1
  exact absurd h1 (by decide : ¬ ((2 : Fin 4) = nextCorner 0 ∨ (0 : Fin 4) = nextCorner 2))

theorem vertexPosition_corner :
    vertexPosition sixDisk twoPoints (Sum.inl (2 : Fin 4)) = !₂[1, 1] := rfl

theorem vertexPosition_interior :
    vertexPosition sixDisk twoPoints (Sum.inr (1 : Fin 2)) = !₂[3 / 4, 1 / 2] := rfl

theorem vertexPosition_ne : vertexPosition sixDisk twoPoints (Sum.inr (0 : Fin 2)) ≠
    vertexPosition sixDisk twoPoints (Sum.inr (1 : Fin 2)) := by
  intro h
  have := congrArg (fun p : Plane => p 0) h
  change (1 / 4 : ℝ) = 3 / 4 at this
  norm_num at this

/-- The midpoint of the edge between the two interior vertices of `sixDisk`. -/
def edgeMidpoint : ↥(underlyingSpace sixDisk.complex) :=
  ⟨(Sum.elim ![0, 0, 0, 0] ![1 / 2, 1 / 2] : Fin 4 ⊕ Fin 2 → ℝ),
    (mem_sixComplex _).2 (by norm_num)⟩

theorem drawingMap_edgeMidpoint : drawingMap sixDisk twoPoints edgeMidpoint = !₂[1 / 2, 1 / 2] := by
  apply plane_ext
  · refine (six_sum edgeMidpoint.val).1.trans ?_
    norm_num [edgeMidpoint]
  · refine (six_sum edgeMidpoint.val).2.trans ?_
    norm_num [edgeMidpoint]

theorem drawingMap_ne : drawingMap sixDisk twoPoints edgeMidpoint ≠ !₂[1 / 4, 1 / 2] := by
  rw [drawingMap_edgeMidpoint]
  intro h
  have := congrArg (fun p : Plane => p 0) h
  norm_num at this

theorem mem_drawingSpace : twoPoints ∈ drawingSpace sixDisk := twoPoints_mem

private theorem swapped_sum (t : Fin 4 ⊕ Fin 2 → ℝ) :
    (∑ v, t v • Sum.elim corner ![!₂[3 / 4, 1 / 2], !₂[1 / 4, 1 / 2]] v) 0 =
      t (.inl 1) + t (.inl 2) + 3 * t (.inr 0) / 4 + t (.inr 1) / 4 ∧
    (∑ v, t v • Sum.elim corner ![!₂[3 / 4, 1 / 2], !₂[1 / 4, 1 / 2]] v) 1 =
      t (.inl 2) + t (.inl 3) + t (.inr 0) / 2 + t (.inr 1) / 2 := by
  constructor <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_two, corner] <;> ring

/-- Exchanging the positions of the two interior vertices folds the disk over, so it does not give
a drawing. The midpoint of the edge between them has the same image as a point of the triangle on
the corners `1`, `2` and the second interior vertex. -/
theorem swapped_not_mem_drawingSpace :
    ¬ (![!₂[3 / 4, 1 / 2], !₂[1 / 4, 1 / 2]] : Fin 2 → Plane) ∈ drawingSpace sixDisk := by
  rintro ⟨-, h, hh⟩
  let t : ↥(underlyingSpace sixDisk.complex) :=
    ⟨(Sum.elim ![0, 1 / 6, 1 / 6, 0] ![0, 2 / 3] : Fin 4 ⊕ Fin 2 → ℝ),
      (mem_sixComplex _).2 (by norm_num)⟩
  have e : h t = h edgeMidpoint := by
    apply Subtype.ext
    rw [hh, hh]
    apply plane_ext
    · refine (swapped_sum t.val).1.trans (Eq.trans ?_ (swapped_sum edgeMidpoint.val).1.symm)
      norm_num [t, edgeMidpoint]
    · refine (swapped_sum t.val).2.trans (Eq.trans ?_ (swapped_sum edgeMidpoint.val).2.symm)
      norm_num [t, edgeMidpoint]
  have h1 := congrArg (fun s : ↥(underlyingSpace sixDisk.complex) =>
    s.val (Sum.inr (0 : Fin 2))) (h.injective e)
  change (0 : ℝ) = 1 / 2 at h1
  norm_num at h1

theorem exists_admissiblePair : ∃ A : AdmissiblePair square 2, A.T.n = 2 := ⟨sixPair, rfl⟩

theorem not_admissiblePair_of_few_vertices (P : MarkedConvexPolygon) (k : ℕ) :
    ¬ ∃ A : AdmissiblePair P k, A.T.n < k := by
  rintro ⟨A, hA⟩
  have := Fintype.card_le_of_injective A.v A.v_injective
  simp only [Fintype.card_fin] at this
  omega

theorem constraintMap_sixDrawing :
    constraintMap sixPair differenceMap sixDrawing = fun _ => -1 / 2 := by
  funext _
  change (1 / 4 : ℝ) - 3 / 4 = -1 / 2
  norm_num

theorem constraintMap_sixDrawing_ne : constraintMap sixPair differenceMap sixDrawing ≠ 0 := by
  rw [constraintMap_sixDrawing]
  intro h
  have := congrFun h 0
  norm_num at this

theorem zero_mem_constraintBase : (0 : Fin 1 → ℝ) ∈ constraintBase square differenceMap := by
  refine ⟨fun _ => !₂[1 / 2, 1 / 2], fun _ => (square_interior _).2 (by norm_num), ?_⟩
  ext; simp [differenceMap]

/-- The extreme value `1` of the difference is not taken at interior points. -/
theorem one_not_mem_constraintBase :
    ¬ (fun _ => 1 : Fin 1 → ℝ) ∈ constraintBase square differenceMap := by
  rintro ⟨z, hz, h⟩
  have h0 := (square_interior _).1 (hz 0)
  have h1 := (square_interior _).1 (hz 1)
  have h2 : z 0 0 - z 1 0 = 1 := congrFun h 0
  linarith [h0.1.2, h1.1.1]

/-! ## 9. Tests for the winding function -/

theorem isSideNormalAt_left : IsSideNormalAt square (0 : Fin 4) Real.pi := by
  unfold IsSideNormalAt
  rw [unitVector_pi]
  refine ⟨(maxFace_left _).2 (by simp [square, corner]), !₂[0, 0],
    (maxFace_left _).2 (by norm_num), !₂[0, 1], (maxFace_left _).2 (by norm_num), fun h => ?_⟩
  have := congrArg (fun p : Plane => p 1) h
  norm_num at this

/-- The corner `(0,0)` is not on the right side. -/
theorem not_isSideNormalAt_right : ¬ IsSideNormalAt square (0 : Fin 4) 0 := by
  unfold IsSideNormalAt
  rw [unitVector_zero, maxFace_right]
  simp [square, corner]

/-- The outward direction `(-1,-1)/√2` exposes the corner `(0,0)` alone, so it is not a side
normal there. -/
theorem not_isSideNormalAt_diagonal :
    ¬ IsSideNormalAt square (0 : Fin 4) (Real.pi / 4 + Real.pi) := by
  rintro ⟨-, p, ⟨hp, hpm⟩, q, ⟨hq, hqm⟩, hpq⟩
  have hc : 0 < √2 / 2 := by positivity
  have h0 : unitVector (Real.pi / 4 + Real.pi) = !₂[-(√2 / 2), -(√2 / 2)] := by
    apply plane_ext <;> simp [unitVector, Real.cos_add_pi, Real.sin_add_pi]
  have key : ∀ p ∈ square.carrier, (∀ r ∈ square.carrier,
      inner ℝ (unitVector (Real.pi / 4 + Real.pi)) r ≤
        inner ℝ (unitVector (Real.pi / 4 + Real.pi)) p) → p = !₂[0, 0] := by
    intro p hp hm
    have h := hm !₂[0, 0] ((square_carrier _).2 (by norm_num))
    rw [h0, inner_plane, inner_plane] at h
    obtain ⟨⟨h1, -⟩, h2, -⟩ := (square_carrier p).1 hp
    simp at h
    apply plane_ext <;> simp <;> nlinarith
  exact hpq ((key p hp hpm).trans (key q hq hqm).symm)

/-- Every corner of the square has a side normal. -/
theorem exists_sideNormals : ∃ β : Fin square.m → ℝ, ∀ b, IsSideNormalAt square b (β b) := by
  refine ⟨(![Real.pi, 0, 0, Real.pi] : Fin 4 → ℝ), fun b => ?_⟩
  have hl : (maxFace square !₂[-1, 0]).Nontrivial :=
    unitVector_pi ▸ isSideNormalAt_left.2
  have hr : (maxFace square !₂[1, 0]).Nontrivial := by
    refine ⟨!₂[1, 0], (maxFace_right _).2 (by norm_num), !₂[1, 1],
      (maxFace_right _).2 (by norm_num), fun h => ?_⟩
    have := congrArg (fun p : Plane => p 1) h
    norm_num at this
  change Fin 4 at b
  fin_cases b
  · exact isSideNormalAt_left
  · exact ⟨unitVector_zero ▸ (maxFace_right _).2 (by simp [square, corner]), unitVector_zero ▸ hr⟩
  · exact ⟨unitVector_zero ▸ (maxFace_right _).2 (by simp [square, corner]), unitVector_zero ▸ hr⟩
  · exact ⟨unitVector_pi ▸ (maxFace_left _).2 (by simp [square, corner]), unitVector_pi ▸ hl⟩

theorem sixDrawing_mem_directedDrawings :
    sixDrawing ∈ directedDrawings sixPair 0 1 (unitVector Real.pi) := by
  change 0 < inner ℝ (unitVector Real.pi) (twoPoints 0 - twoPoints 1)
  rw [unitVector_pi, inner_plane]
  norm_num [twoPoints]

theorem sixDrawing_not_mem_directedDrawings :
    ¬ sixDrawing ∈ directedDrawings sixPair 0 1 (unitVector 0) := by
  change ¬ 0 < inner ℝ (unitVector 0) (twoPoints 0 - twoPoints 1)
  rw [unitVector_zero, inner_plane]
  norm_num [twoPoints]

theorem exists_guidePath : ∃ γ : GuidePath sixPair 0 1, γ.M = 1 := ⟨sixGuide, rfl⟩

/-- No guide path ends at the vertex it has to avoid. -/
theorem not_guidePath_self {P : MarkedConvexPolygon} {k : ℕ} (A : AdmissiblePair P k)
    (i : Fin k) : ¬ Nonempty (GuidePath A i i) :=
  fun ⟨γ⟩ => γ.avoids _ γ.g_last

private theorem arg_neg_im (a b : ℝ) (ha : 0 < a) : Complex.arg ⟨a, -b⟩ = -Complex.arg ⟨a, b⟩ := by
  have h : (⟨a, -b⟩ : ℂ) = (starRingEnd ℂ) ⟨a, b⟩ := rfl
  rw [h, Complex.arg_conj, ite_eq_right]
  intro h'
  exact absurd (Complex.arg_eq_pi_iff.1 h').1 (not_lt.2 ha.le)

/-- Seen from `(3/4, 1/2)`, the step from `(0,0)` to `(1/4, 1/2)` is a clockwise turn. -/
theorem totalTurn_sixGuide :
    totalTurn sixGuide sixDrawing = -Complex.arg ⟨3 / 4, 1 / 2⟩ := by
  have h : totalTurn sixGuide sixDrawing =
      signedAngle (corner 0 - twoPoints 1) (twoPoints 0 - twoPoints 1) :=
    Fin.sum_univ_one _
  have h2 : (⟨3 / 8, -(1 / 4)⟩ : ℂ) = ((1 / 2 : ℝ) : ℂ) * ⟨3 / 4, -(1 / 2)⟩ := by
    apply Complex.ext <;> simp <;> norm_num
  have h3 : signedAngle (corner 0 - twoPoints 1) (twoPoints 0 - twoPoints 1) =
      Complex.arg ⟨3 / 8, -(1 / 4)⟩ := by
    unfold signedAngle
    congr 2 <;> norm_num [corner, twoPoints]
  rw [h, h3, h2, Complex.arg_real_mul _ (by norm_num), arg_neg_im _ _ (by norm_num)]

theorem totalTurn_sixGuide_ne : totalTurn sixGuide sixDrawing ≠ 0 := by
  rw [totalTurn_sixGuide, neg_ne_zero]
  intro h
  have := (Complex.arg_eq_zero_iff.1 h).2
  norm_num at this

theorem windingFunction_sum (m : ℤ) :
    windingFunction sixGuide (Real.pi - m * (2 * Real.pi)) (fun _ => Real.pi) sixDrawing = m := by
  have hu : unitVector (Real.pi - m * (2 * Real.pi)) = !₂[-1, 0] := by
    rw [← unitVector_pi]
    apply plane_ext
    · exact Real.cos_sub_int_mul_two_pi _ _
    · exact Real.sin_sub_int_mul_two_pi _ _
  have h1 : argumentNear (Real.pi - m * (2 * Real.pi)) (twoPoints 0 - twoPoints 1) =
      Real.pi - m * (2 * Real.pi) := by
    unfold argumentNear signedAngle
    rw [hu, add_eq_left, Complex.arg_eq_zero_iff]
    norm_num [twoPoints]
  have h2 : argumentNear Real.pi (corner 0 - twoPoints 1) =
      Real.pi + Complex.arg ⟨3 / 4, 1 / 2⟩ := by
    unfold argumentNear signedAngle
    rw [unitVector_pi]
    congr 3 <;> norm_num [corner, twoPoints]
  change (totalTurn sixGuide sixDrawing -
    argumentNear (Real.pi - m * (2 * Real.pi)) (twoPoints 0 - twoPoints 1) +
    argumentNear Real.pi (corner 0 - twoPoints 1)) / (2 * Real.pi) = m
  rw [totalTurn_sixGuide, h1, h2, div_eq_iff (by positivity)]
  ring

/-- With the angle `π` for the direction `(-1,0)` and for the left side normal, the straight step
from `(0,0)` to the first interior vertex has winding value `0`. -/
theorem windingFunction_eq_zero :
    windingFunction sixGuide Real.pi (fun _ => Real.pi) sixDrawing = 0 := by
  simpa using windingFunction_sum 0

/-- With the angle `-π` for the same direction the value is `1`. -/
theorem windingFunction_ne_zero :
    windingFunction sixGuide (-Real.pi) (fun _ => Real.pi) sixDrawing ≠ 0 := by
  have h := windingFunction_sum 1
  have e : Real.pi - ((1 : ℤ) : ℝ) * (2 * Real.pi) = -Real.pi := by push_cast; ring
  rw [e] at h
  rw [h]
  norm_num
/-! ## 10. Witnesses for the hypotheses -/

set_option linter.unusedVariables false in
/-- Values for all the variables and hypotheses of `linear_constraints_connected_fibres`. -/
theorem linear_constraints_connected_fibres_nonvacuous :
    ∃ (k s : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ s) (P : MarkedConvexPolygon)
      (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)), True :=
  ⟨2, 1, by norm_num, le_rfl, square, differenceMap, trivial⟩

/-- The hypotheses of Part 2 can hold: condition (c) is true for the first coordinate of one point
on the square, there is an admissible pair, and `S` can be a nonempty subset of `B`. -/
theorem part_two_nonvacuous : ∃ L : (Fin 1 → Plane) →ₗ[ℝ] (Fin 1 → ℝ), L ≠ 0 ∧
    CommonMaxFaces square (rowSpace L) ∧ ∃ A : AdmissiblePair square 1,
      (drawingSpace A.T).Nonempty ∧ ∃ S : Set ↥(constraintBase square L), S.Nonempty := by
  let L : (Fin 1 → Plane) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun z _ => z 0 0
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  refine ⟨L, fun h => ?_, commonMaxFaces_one _, sixPairOne, ⟨twoPoints, twoPoints_mem⟩,
    Set.univ, ⟨⟨_, ⟨fun _ => !₂[1 / 2, 1 / 2], fun _ => (square_interior _).2 (by norm_num),
      rfl⟩⟩, trivial⟩⟩
  have := congrFun (LinearMap.congr_fun h fun _ => !₂[1, 0]) 0
  simp [L] at this

/-- The hypotheses of Part 3 can hold: condition (c) fails for the difference of the first
coordinates of two points on the square, there is an admissible pair with a drawing in `𝒢` and a
guide path, the direction has an angle, side normals exist, and there are numbers `N` and `n` as in
the last clause. -/
theorem part_three_nonvacuous : ¬ CommonMaxFaces square (rowSpace differenceMap) ∧
    (∃ (A : AdmissiblePair square 2) (i j : Fin 2) (α₀ : ℝ) (β : Fin square.m → ℝ),
      i ≠ j ∧ (directedDrawings A i j (unitVector α₀)).Nonempty ∧ Nonempty (GuidePath A i j) ∧
        ∀ b, IsSideNormalAt square b (β b)) ∧ ∃ N n : ℕ, 1 ≤ N ∧ 2 + 4 * N ≤ n + 3 := by
  obtain ⟨β, hβ⟩ := exists_sideNormals
  exact ⟨not_commonMaxFaces_differenceMap, ⟨sixPair, 0, 1, Real.pi, β, by decide,
    ⟨sixDrawing, sixDrawing_mem_directedDrawings⟩, ⟨sixGuide⟩, hβ⟩, 2, 7, by norm_num, by norm_num⟩

/-- The hypotheses of Part 5 can hold: the square has square coordinates and a triangulation with
two interior vertices, no dividing edge and a drawing. -/
theorem part_five_nonvacuous : ∃ X Y : Plane →ᵃ[ℝ] ℝ, SquareCoordinates square X Y ∧
    ∃ T : TriangulatedDisk square, NoDividingEdge T ∧ (drawingSpace T).Nonempty ∧
      ∃ v w : Fin T.n, v ≠ w :=
  ⟨coordinate 0, coordinate 1, squareCoordinates_square, sixDisk, sixDisk_noDividingEdge,
    ⟨twoPoints, twoPoints_mem⟩, (0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1)⟩

/-! ## 11. The listed points are the corners and points of the sides -/

/-- Every corner is listed. -/
theorem extremePoints_subset_range (P : MarkedConvexPolygon) :
    Set.extremePoints ℝ P.carrier ⊆ Set.range P.p :=
  extremePoints_convexHull_subset

/-- All of `P` lies weakly to the left of the line from a listed point to the next one. -/
theorem signedArea_next_nonneg (P : MarkedConvexPolygon) (q : Fin P.m) (x : Plane)
    (hx : x ∈ P.carrier) : 0 ≤ signedArea (P.p q) (P.p (P.next q)) x := by
  have hc : Convex ℝ {y : Plane | 0 ≤ signedArea (P.p q) (P.p (P.next q)) y} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    have h : signedArea (P.p q) (P.p (P.next q)) (a • y + b • z) =
        a * signedArea (P.p q) (P.p (P.next q)) y +
          b * signedArea (P.p q) (P.p (P.next q)) z := by
      obtain rfl : b = 1 - a := by linarith
      simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h]
    positivity
  refine convexHull_min ?_ hc hx
  rintro _ ⟨r, rfl⟩
  have rot : ∀ a b c : Plane, signedArea a b c = signedArea b c a := by
    intro a b c; simp only [signedArea]; ring
  change 0 ≤ signedArea (P.p q) (P.p (P.next q)) (P.p r)
  have hm := P.three_le
  by_cases hq : q.val + 1 < P.m
  · have hn : (P.next q).val = q.val + 1 := Nat.mod_eq_of_lt hq
    rcases lt_trichotomy r.val q.val with h | h | h
    · rw [← rot]
      exact P.counterclockwise r q _ h (by rw [Fin.lt_def, hn]; omega)
    · rw [Fin.ext h]
      exact le_of_eq (by simp only [signedArea]; ring)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · rw [show r = P.next q from Fin.ext (by rw [hn]; exact h'.symm)]
        exact le_of_eq (by simp only [signedArea]; ring)
      · exact P.counterclockwise q _ r (by rw [Fin.lt_def, hn]; omega)
          (by rw [Fin.lt_def, hn]; exact h')
  · have hq' : q.val + 1 = P.m := by have := q.2; omega
    have hn : (P.next q).val = 0 := by
      change (q.val + 1) % P.m = 0
      rw [hq', Nat.mod_self]
    rw [rot]
    by_cases h0 : r.val = 0
    · rw [show r = P.next q from Fin.ext (by rw [hn, h0])]
      exact le_of_eq (by simp only [signedArea]; ring)
    by_cases h1 : r.val = q.val
    · rw [Fin.ext h1]
      exact le_of_eq (by simp only [signedArea]; ring)
    · have := r.2
      exact P.counterclockwise _ r q (by rw [Fin.lt_def, hn]; omega) (by rw [Fin.lt_def]; omega)

/-- Every listed point is on the boundary of `P`. -/
theorem listed_mem_frontier (P : MarkedConvexPolygon) (q : Fin P.m) :
    P.p q ∈ frontier P.carrier := by
  refine ⟨subset_closure (subset_convexHull ℝ _ ⟨q, rfl⟩), fun hi => ?_⟩
  have hne : P.next q ≠ q := by
    intro h
    have hv : (q.val + 1) % P.m = q.val := congrArg Fin.val h
    have := P.three_le
    have hq := q.2
    by_cases hl : q.val + 1 < P.m
    · rw [Nat.mod_eq_of_lt hl] at hv; omega
    · rw [show q.val + 1 = P.m by omega, Nat.mod_self] at hv; omega
  set a := P.p q with ha
  set b := P.p (P.next q) with hb
  have hab : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    by_contra h
    have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    exact hne (P.p_injective (plane_ext (sub_eq_zero.1 h0) (sub_eq_zero.1 h1)))
  have hc : Continuous fun ε : ℝ => a + ε • (!₂[b 1 - a 1, -(b 0 - a 0)] : Plane) := by fun_prop
  have hev := (hc.tendsto 0).eventually
    (show ∀ᶠ y in nhds (a + (0 : ℝ) • (!₂[b 1 - a 1, -(b 0 - a 0)] : Plane)),
      y ∈ interior P.carrier by
        rw [zero_smul, add_zero]; exact isOpen_interior.mem_nhds hi)
  obtain ⟨ε, h1, h2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have h3 := signedArea_next_nonneg P q _ (interior_subset h1)
  have h4 : signedArea a b (a + ε • (!₂[b 1 - a 1, -(b 0 - a 0)] : Plane)) =
      -(ε * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)) := by
    simp [signedArea]; ring
  rw [← ha, ← hb, h4] at h3
  have := mul_pos (show 0 < ε from h2) hab
  linarith

end LinearConstraintsConnectedFibresAllDrawings.Sanity
