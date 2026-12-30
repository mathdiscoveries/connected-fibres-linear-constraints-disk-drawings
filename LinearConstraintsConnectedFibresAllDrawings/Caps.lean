/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Faces
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# When the face condition fails

Some tuple of the row space then has two disjoint maximal faces. There is a direction `ν` in which
every point of `P` where the first functional is nearly maximal lies strictly further than every
point of `P` where the second one is nearly maximal.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

variable {P : MarkedConvexPolygon} {k : ℕ} {U : Submodule ℝ (Fin k → Plane)}

/-- Three pairwise meeting maximal faces without a common point: the opposite faces of the first
two do not meet. -/
theorem opposite_disjoint {u v w p a b : Plane} (hp : p ∈ maxFace P u ∧ p ∈ maxFace P v)
    (ha : a ∈ maxFace P u ∧ a ∈ maxFace P w) (hb : b ∈ maxFace P v ∧ b ∈ maxFace P w)
    (hpw : p ∉ maxFace P w) (hav : a ∉ maxFace P v) (hbu : b ∉ maxFace P u) :
    ¬ ∃ q, q ∈ maxFace P (-u) ∧ q ∈ maxFace P (-v) := by
  rintro ⟨q, h1, h2⟩
  have gap : ∀ {u p b : Plane}, p ∈ maxFace P u → b ∈ P.carrier → b ∉ maxFace P u →
      0 < inner ℝ u (p - b) := by
    intro u p b hp hb hbu
    refine lt_of_le_of_ne ((mem_maxFace.1 hp).2 b hb) fun h0 => hbu ⟨hb, fun z hz => ?_⟩
    have := hp.2 z hz
    rw [inner_sub_right] at h0; linarith
  have g1 := gap hp.1 hb.1.1 hbu
  have g2 := gap hp.2 ha.1.1 hav
  have g3 := gap ha.2 hp.1.1 hpw
  have e1 := maxFace_inner hp.1 ha.1
  have e2 := maxFace_inner hp.2 hb.1
  have e3 := maxFace_inner ha.2 hb.2
  have q1 := (mem_maxFace.1 h1).2 b hb.1.1
  have q2 := (mem_maxFace.1 h2).2 a ha.1.1
  have q3 := (mem_maxFace.1 ha.2).2 q h1.1
  rw [inner_neg_left] at q1 q2
  -- the affine relation between the three deficits
  set α := inner ℝ u (p - b) with hα
  set β := inner ℝ v (p - a) with hβ
  set γ := inner ℝ w (a - p) with hγ
  let W : Plane := α⁻¹ • u + β⁻¹ • v + γ⁻¹ • w
  let c : ℝ := α⁻¹ * inner ℝ u p + β⁻¹ * inner ℝ v p + γ⁻¹ * inner ℝ w a - 1
  have hW : ∀ x, aff W c x = 1 - α⁻¹ * inner ℝ u (p - x) - β⁻¹ * inner ℝ v (p - x) -
      γ⁻¹ * inner ℝ w (a - x) := by
    intro x
    simp only [aff, W, c, inner_add_left, real_inner_smul_left, inner_sub_right]; ring
  have hne : signedArea p a b ≠ 0 := by
    intro h0
    have hpa : p - a ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hp; exact hav hp.2
    have hz : cr (p - a) (b - p) = 0 := by
      simp only [cr, signedArea, PiLp.sub_apply] at *; linarith
    obtain ⟨c, hc⟩ := parallel_of_cr hpa hz
    have : inner ℝ u (b - p) = 0 := by rw [hc, inner_smul_right, e1, mul_zero]
    rw [inner_sub_right] at this
    rw [hα, inner_sub_right] at g1
    linarith
  have z : W = 0 ∧ c = 0 := by
    refine aff_eq_zero_of_three hne ?_ ?_ ?_
    · rw [hW, sub_self, inner_zero_right, inner_zero_right, ← hγ, inv_mul_cancel₀ g3.ne']; ring
    · rw [hW, e1, ← hβ, sub_self, inner_zero_right, inv_mul_cancel₀ g2.ne']; ring
    · rw [hW, e2, e3, ← hα, inv_mul_cancel₀ g1.ne']; ring
  have hq := hW q
  rw [z.1, z.2] at hq
  simp only [aff, inner_zero_left, sub_self] at hq
  have k1 : 1 ≤ α⁻¹ * inner ℝ u (p - q) := by
    rw [← inv_mul_cancel₀ g1.ne']
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 g1).le
    rw [hα]
    simp only [inner_sub_right] at q1 ⊢; linarith
  have k2 : 1 ≤ β⁻¹ * inner ℝ v (p - q) := by
    rw [← inv_mul_cancel₀ g2.ne']
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 g2).le
    rw [hβ]
    simp only [inner_sub_right] at q2 ⊢; linarith
  have k3 : 0 ≤ γ⁻¹ * inner ℝ w (a - q) := mul_nonneg (inv_pos.2 g3).le q3
  linarith

/-- If the face condition fails, some tuple of `U` has two disjoint maximal faces. -/
theorem exists_disjoint_faces (h : ¬ CommonMaxFaces P U) :
    ∃ u ∈ U, ∃ i j : Fin k, ¬ ∃ p, p ∈ maxFace P (u i) ∧ p ∈ maxFace P (u j) := by
  by_contra hno
  push Not at hno
  apply h
  intro u hu
  have hP0 : P.p ⟨0, by have := P.three_le; omega⟩ ∈ P.carrier := P.p_mem _
  by_cases h0 : ∃ i, u i ≠ 0
  swap
  · push Not at h0
    exact ⟨_, fun l => by rw [h0 l]; exact maxFace_zero hP0⟩
  obtain ⟨i, hi⟩ := h0
  by_cases hpar : ∀ l, cr (u i) (u l) = 0
  · obtain ⟨p, hp⟩ := maxFace_nonempty P (u i)
    refine ⟨p, fun l => ?_⟩
    obtain ⟨c, hc⟩ := parallel_of_cr hi (hpar l)
    obtain ⟨q, h1, h2⟩ := hno u hu i l
    rw [hc] at h2 ⊢
    refine maxFace_smul ?_ hp
    by_contra hc0
    push Not at hc0
    exact maxFace_disjoint_neg hi hc0 h1 h2
  · push Not at hpar
    obtain ⟨j, hj⟩ := hpar
    obtain ⟨p, hp⟩ := hno u hu i j
    have single : ∀ q, q ∈ maxFace P (u i) → q ∈ maxFace P (u j) → q = p := fun q h1 h2 =>
      sub_eq_zero.1 (eq_zero_of_inner hj (maxFace_inner h1 hp.1) (maxFace_inner h2 hp.2))
    refine ⟨p, fun l => ?_⟩
    by_contra hl
    obtain ⟨a, ha⟩ := hno u hu i l
    obtain ⟨b, hb⟩ := hno u hu j l
    refine opposite_disjoint hp ha hb hl (fun h' => ?_) (fun h' => ?_)
      (hno (-u) (U.neg_mem hu) i j)
    · rw [single a ha.1 h'] at ha; exact hl ha.2
    · rw [single b h' hb.1] at hb; exact hl hb.2

/-- If two functionals have disjoint maximal faces, then in a fixed direction every point of `P`
where the first one is nearly maximal lies strictly further than every point of `P` where the second
one is nearly maximal. -/
theorem exists_caps {u v : Plane} (h : ¬ ∃ p, p ∈ maxFace P u ∧ p ∈ maxFace P v) :
    ∃ (ν : Plane) (ε : ℝ), ‖ν‖ = 1 ∧ 0 < ε ∧ ∀ p₀ ∈ maxFace P u, ∀ q₀ ∈ maxFace P v,
      ∀ p ∈ P.carrier, ∀ q ∈ P.carrier, inner ℝ u (p₀ - p) < ε → inner ℝ v (q₀ - q) < ε →
        0 < inner ℝ ν (p - q) := by
  have closed : ∀ u : Plane, IsClosed (maxFace P u) := by
    intro u
    have : maxFace P u = P.carrier ∩ ⋂ q ∈ P.carrier, {p | inner ℝ u q ≤ inner ℝ u p} := by
      ext p; simp [maxFace]
    rw [this]
    exact P.isCompact.isClosed.inter (isClosed_biInter fun q _ =>
      isClosed_le continuous_const (by fun_prop))
  have comp : ∀ u : Plane, IsCompact (maxFace P u) := fun u =>
    P.isCompact.of_isClosed_subset (closed u) fun p hp => hp.1
  have conv : ∀ u : Plane, Convex ℝ (maxFace P u) := by
    intro u p hp q hq a b ha hb hab
    refine ⟨P.convex hp.1 hq.1 ha hb hab, fun z hz => ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hp.2 z hz) ha
    have h2 := mul_le_mul_of_nonneg_left (hq.2 z hz) hb
    have h3 : (inner ℝ u z : ℝ) = a * inner ℝ u z + b * inner ℝ u z := by
      rw [← add_mul, hab, one_mul]
    linarith
  obtain ⟨f, s, t, hs, hst, ht⟩ := geometric_hahn_banach_compact_closed (conv v) (comp v) (conv u)
    (closed u) (Set.disjoint_left.2 fun p h1 h2 => h ⟨p, h2, h1⟩)
  let ν₀ : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hν : ∀ x, (inner ℝ ν₀ x : ℝ) = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hν0 : ν₀ ≠ 0 := by
    intro h0
    obtain ⟨p, hp⟩ := maxFace_nonempty P u
    obtain ⟨q, hq⟩ := maxFace_nonempty P v
    have h1 := hs q hq
    have h2 := ht p hp
    rw [← hν, h0, inner_zero_left] at h1 h2
    linarith
  -- the value of a functional on the compact set beyond the middle is bounded away from its maximum
  have cap : ∀ (u : Plane) (C : Set Plane), IsClosed C → (∀ p ∈ maxFace P u, p ∉ C) →
      ∃ ε > 0, ∀ p₀ ∈ maxFace P u, ∀ p ∈ P.carrier, inner ℝ u (p₀ - p) < ε → p ∉ C := by
    intro u C hC hdis
    rcases (P.carrier ∩ C).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun _ _ p hp _ hpC =>
        (he ▸ (⟨hp, hpC⟩ : p ∈ P.carrier ∩ C) : p ∈ (∅ : Set Plane))⟩
    · obtain ⟨m, hm, hmax⟩ := (P.isCompact.inter_right hC).exists_isMaxOn hne
        (f := fun x => inner ℝ u x) (by fun_prop)
      obtain ⟨p₁, hp₁⟩ := maxFace_nonempty P u
      have hpos : 0 < inner ℝ u (p₁ - m) := by
        refine lt_of_le_of_ne ((mem_maxFace.1 hp₁).2 m hm.1) fun h0 => hdis m ⟨hm.1, fun z hz => ?_⟩
          hm.2
        have := hp₁.2 z hz
        rw [inner_sub_right] at h0; linarith
      refine ⟨_, hpos, fun p₀ hp₀ p hp hlt hpC => ?_⟩
      have h1 : inner ℝ u p ≤ inner ℝ u m := hmax ⟨hp, hpC⟩
      have h2 := hp₀.2 p₁ hp₁.1
      rw [inner_sub_right, inner_sub_right] at hlt
      linarith
  obtain ⟨ε₁, h1, h1'⟩ := cap u {x | f x ≤ (s + t) / 2} (isClosed_le f.continuous continuous_const)
    fun p hp hC => by
      have h1 : f p ≤ (s + t) / 2 := hC
      have := ht p hp; linarith
  obtain ⟨ε₂, h2, h2'⟩ := cap v {x | (s + t) / 2 ≤ f x} (isClosed_le continuous_const f.continuous)
    fun p hp hC => by
      have h1 : (s + t) / 2 ≤ f p := hC
      have := hs p hp; linarith
  refine ⟨‖ν₀‖⁻¹ • ν₀, min ε₁ ε₂, ?_, lt_min h1 h2, fun p₀ hp₀ q₀ hq₀ p hp q hq hp' hq' => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hν0)]
  · have a1 := h1' p₀ hp₀ p hp (hp'.trans_le (min_le_left _ _))
    have a2 := h2' q₀ hq₀ q hq (hq'.trans_le (min_le_right _ _))
    simp only [Set.mem_ofPred_eq, not_le] at a1 a2
    rw [real_inner_smul_left, inner_sub_right, hν, hν]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hν0)) (by linarith)

/-- The total deficit of a tuple below the maxima of the functionals `u l`. -/
def deficit (P : MarkedConvexPolygon) (u : Fin k → Plane) (z : Fin k → Plane) : ℝ :=
  ∑ l, inner ℝ (u l) ((maxFace_nonempty P (u l)).choose - z l)

theorem deficit_eq (u z z' : Fin k → Plane)
    (h : ∑ l, inner ℝ (u l) (z l) = (∑ l, inner ℝ (u l) (z' l) : ℝ)) :
    deficit P u z = deficit P u z' := by
  simp only [deficit, inner_sub_right, Finset.sum_sub_distrib, h]

theorem le_deficit (u : Fin k → Plane) {z : Fin k → Plane} (hz : ∀ l, z l ∈ P.carrier) (l : Fin k) :
    inner ℝ (u l) ((maxFace_nonempty P (u l)).choose - z l) ≤ deficit P u z :=
  Finset.single_le_sum (f := fun l => (inner ℝ (u l) ((maxFace_nonempty P (u l)).choose - z l) : ℝ))
    (fun l _ => (mem_maxFace.1 (maxFace_nonempty P (u l)).choose_spec).2 _ (hz l))
    (Finset.mem_univ l)

theorem continuous_deficit (P : MarkedConvexPolygon) (u : Fin k → Plane) :
    Continuous (deficit P u) := by
  unfold deficit
  fun_prop

end LinearConstraintsConnectedFibresAllDrawings
