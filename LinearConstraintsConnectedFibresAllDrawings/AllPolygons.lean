/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Classify

/-!
# Linear maps that work for every polygon

For `k ≥ 1`, condition (c) holds for all polygons exactly when the linear map factors through one
weighted centre, with nonnegative weights of sum one.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

variable {k : ℕ}

/-- The triangle with three given corners in counterclockwise order. -/
def triangle (a b c : Plane) (h : 0 < signedArea a b c) : MarkedConvexPolygon where
  m := 3
  three_le := le_rfl
  p := ![a, b, c]
  p_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      (exfalso; subst hij; simp only [signedArea] at h; linarith)
  counterclockwise := by
    intro i j l hij hjl
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hl : l = 2 := by omega
    subst hi hj hl
    exact h.le
  not_collinear := ⟨0, 1, 2, h.ne'⟩

/-- Two nonzero functionals that are not positive multiples of each other have disjoint maximal faces on
some triangle. -/
theorem exists_triangle_disjoint {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ¬ ∃ c : ℝ, 0 ≤ c ∧ v = c • u) :
    ∃ Q : MarkedConvexPolygon, ¬ ∃ p, p ∈ maxFace Q u ∧ p ∈ maxFace Q v := by
  by_cases h0 : cr u v = 0
  · obtain ⟨c, hc⟩ := parallel_of_cr hu h0
    have hc0 : c < 0 := by
      by_contra hc0
      push Not at hc0
      exact h ⟨c, hc0, hc⟩
    refine ⟨triangle 0 !₂[1, 0] !₂[0, 1] (by simp [signedArea]), ?_⟩
    rintro ⟨p, h1, h2⟩
    rw [hc] at h2
    exact maxFace_disjoint_neg hu hc0 h1 h2
  · let B : Plane := !₂[v 1 / cr u v, -v 0 / cr u v]
    let C : Plane := !₂[-u 1 / cr u v, u 0 / cr u v]
    have uB : (inner ℝ u B : ℝ) = 1 := by
      rw [inner_plane]; simp only [B, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; simp only [cr]; ring
    have vB : (inner ℝ v B : ℝ) = 0 := by
      rw [inner_plane]; simp only [B, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; ring
    have uC : (inner ℝ u C : ℝ) = 0 := by
      rw [inner_plane]; simp only [C, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; ring
    have vC : (inner ℝ v C : ℝ) = 1 := by
      rw [inner_plane]; simp only [C, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; simp only [cr]; ring
    have area : signedArea 0 B C = (cr u v)⁻¹ := by
      simp only [signedArea, B, C, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.zero_apply, sub_zero]
      field_simp; simp only [cr]; ring
    have key : ∀ Q : MarkedConvexPolygon, (∀ q, Q.p q = 0 ∨ Q.p q = B ∨ Q.p q = C) →
        B ∈ Q.carrier → C ∈ Q.carrier → ¬ ∃ p, p ∈ maxFace Q u ∧ p ∈ maxFace Q v := by
      rintro Q hQ hB hC ⟨p, h1, h2⟩
      have k1 := h1.2 B hB
      have k2 := h2.2 C hC
      have k3 : 0 ≤ aff (-(u + v)) (-1) p := by
        refine convexHull_min ?_ (convex_aff_nonneg _ _) h1.1
        rintro _ ⟨q, rfl⟩
        change 0 ≤ aff _ _ _
        rcases hQ q with e | e | e <;> rw [e] <;>
          simp only [aff, inner_neg_left, inner_add_left, inner_zero_right, uB, uC, vB, vC] <;>
          norm_num
      simp only [aff, inner_neg_left, inner_add_left] at k3
      linarith
    rcases lt_or_gt_of_ne h0 with hn | hn
    · refine ⟨triangle 0 C B (by rw [signedArea_swap', area]; exact neg_pos.2 (inv_lt_zero.2 hn)),
        key _ (fun q => ?_) ?_ ?_⟩
      · change Fin 3 at q
        fin_cases q
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact MarkedConvexPolygon.p_mem (P := triangle 0 C B _) (2 : Fin 3)
      · exact MarkedConvexPolygon.p_mem (P := triangle 0 C B _) (1 : Fin 3)
    · refine ⟨triangle 0 B C (by rw [area]; exact inv_pos.2 hn), key _ (fun q => ?_) ?_ ?_⟩
      · change Fin 3 at q
        fin_cases q
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact MarkedConvexPolygon.p_mem (P := triangle 0 B C _) (1 : Fin 3)
      · exact MarkedConvexPolygon.p_mem (P := triangle 0 B C _) (2 : Fin 3)

/-- A triangle without further marked points on its sides has no square coordinates. -/
theorem not_squareCoordinates {P : MarkedConvexPolygon} (hP : P.m = 3) {X Y : Plane →ᵃ[ℝ] ℝ}
    (h : SquareCoordinates P X Y) : False := by
  have cor : ∀ x y : ℝ, x = 0 ∨ x = 1 → y = 0 ∨ y = 1 → ∃ c, X (P.p c) = x ∧ Y (P.p c) = y :=
    fun x y hx hy => box_corner (Z := Unit) (κ := Empty) (h := fun e => e.elim) (fun e => e.elim)
      (fun e => e.elim) h hx hy
  choose c hc using fun s : Bool × Bool => cor (if s.1 then 1 else 0) (if s.2 then 1 else 0)
    (by split_ifs <;> simp) (by split_ifs <;> simp)
  have inj : Function.Injective c := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ he
    have h1 := (hc (a, b)).1.symm.trans ((congrArg (fun q => X (P.p q)) he).trans (hc (a', b')).1)
    have h2 := (hc (a, b)).2.symm.trans ((congrArg (fun q => Y (P.p q)) he).trans (hc (a', b')).2)
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h1 h2 ⊢
  have := Fintype.card_le_of_injective c inj
  simp [hP] at this

/-- The row space of a map that factors through a weighted centre consists of weighted copies of
one vector. -/
theorem commonMaxFaces_of_centre {s : ℕ} {L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)}
    {A : Plane →ₗ[ℝ] (Fin s → ℝ)} {w : Fin k → ℝ} (hw : ∀ l, 0 ≤ w l)
    (hL : ∀ z : Fin k → Plane, L z = A (∑ l, w l • z l)) (Q : MarkedConvexPolygon) :
    CommonMaxFaces Q (rowSpace L) := by
  have key : ∀ u ∈ rowSpace L, ∃ v : Plane, ∀ l, u l = w l • v := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl⟩ := hu
      refine ⟨WithLp.toLp 2 fun c => A (EuclideanSpace.single c 1) a, fun l => ?_⟩
      ext c
      change L (Pi.single l (EuclideanSpace.single c 1)) a = w l * A (EuclideanSpace.single c 1) a
      have : ∑ l', w l' • (Pi.single l (EuclideanSpace.single c (1 : ℝ)) : Fin k → Plane) l' =
          w l • EuclideanSpace.single c 1 := by
        rw [Finset.sum_eq_single l]
        · rw [Pi.single_eq_same]
        · intro l' _ hl; rw [Pi.single_eq_of_ne hl, smul_zero]
        · intro h; exact absurd (Finset.mem_univ l) h
      rw [hL, this, map_smul]; rfl
    | zero => exact ⟨0, fun l => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, fun l => by rw [Pi.add_apply, ha, hb, smul_add]⟩
    | smul c u _ hu =>
      obtain ⟨a, ha⟩ := hu
      exact ⟨c • a, fun l => by rw [Pi.smul_apply, ha, smul_comm]⟩
  intro u hu
  obtain ⟨v, hv⟩ := key u hu
  obtain ⟨p, hp⟩ := maxFace_nonempty Q v
  exact ⟨p, fun l => by rw [hv]; exact maxFace_smul (hw l) hp⟩

theorem exists_centre (hk : 1 ≤ k) {s : ℕ} {L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)}
    (h : ∀ Q : MarkedConvexPolygon, CommonMaxFaces Q (rowSpace L)) :
    ∃ (A : Plane →ₗ[ℝ] (Fin s → ℝ)) (w : Fin k → ℝ),
      (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 ∧ ∀ z : Fin k → Plane, L z = A (∑ l, w l • z l) := by
  -- it is enough to write every tuple of the row space with the same weights
  suffices hs : ∃ w : Fin k → ℝ, (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 ∧
      ∀ u ∈ rowSpace L, ∃ v : Plane, ∀ l, u l = w l • v by
    obtain ⟨w, hw, hw1, hU⟩ := hs
    choose v hv using fun a : Fin s => hU (coefficientTuple L a) (Submodule.subset_span ⟨a, rfl⟩)
    refine ⟨LinearMap.pi fun a => innerₗ Plane (v a), w, hw, hw1, fun z => ?_⟩
    funext a
    rw [← coefficientTuple_spec]
    change _ = (inner ℝ (v a) (∑ l, w l • z l) : ℝ)
    rw [inner_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [hv, real_inner_smul_left, inner_smul_right]
  let Q₀ : MarkedConvexPolygon := triangle 0 !₂[1, 0] !₂[0, 1] (by simp [signedArea])
  rcases fourCases_of_commonMaxFaces (h Q₀) with hd | ⟨-, u, hU, -, -⟩ | ⟨-, w, hw, hw1, hU⟩ |
    ⟨-, X, Y, hXY, -⟩
  · rw [Submodule.finrank_eq_zero.1 hd]
    refine ⟨Pi.single ⟨0, hk⟩ 1, fun l => ?_, by simp, fun u hu => ⟨0, fun l => ?_⟩⟩
    · by_cases hl : l = ⟨0, hk⟩
      · subst hl; simp
      · rw [Pi.single_eq_of_ne hl]
    · rw [(Submodule.mem_bot ℝ).1 hu]; simp
  · by_cases hu0 : ∃ i, u i ≠ 0
    · obtain ⟨i, hi⟩ := hu0
      have huU : u ∈ rowSpace L := by rw [hU]; exact Submodule.mem_span_singleton_self u
      have mul : ∀ l, ∃ c : ℝ, 0 ≤ c ∧ u l = c • u i := by
        intro l
        by_cases hl : u l = 0
        · exact ⟨0, le_rfl, by rw [hl, zero_smul]⟩
        by_contra hno
        obtain ⟨Q, hQ⟩ := exists_triangle_disjoint hi hl hno
        obtain ⟨p, hp⟩ := h Q u huU
        exact hQ ⟨p, hp i, hp l⟩
      choose c hc0 hc using mul
      have hci : 0 < c i := by
        refine lt_of_le_of_ne (hc0 i) fun h0 => hi ?_
        rw [hc i, ← h0, zero_smul]
      have sc : 0 < ∑ l, c l := Finset.sum_pos' (fun l _ => hc0 l) ⟨i, Finset.mem_univ _, hci⟩
      refine ⟨fun l => c l / ∑ l, c l, fun l => div_nonneg (hc0 l) sc.le,
        by rw [← Finset.sum_div, div_self sc.ne'], fun v hv => ?_⟩
      rw [hU, Submodule.mem_span_singleton] at hv
      obtain ⟨t, rfl⟩ := hv
      refine ⟨(t * ∑ l, c l) • u i, fun l => ?_⟩
      rw [Pi.smul_apply, hc l, smul_smul, smul_smul]
      congr 1
      field_simp
    · push Not at hu0
      refine ⟨Pi.single ⟨0, hk⟩ 1, fun l => ?_, by simp, fun v hv => ⟨0, fun l => ?_⟩⟩
      · by_cases hl : l = ⟨0, hk⟩
        · subst hl; simp
        · rw [Pi.single_eq_of_ne hl]
      · rw [hU, Submodule.mem_span_singleton] at hv
        obtain ⟨t, rfl⟩ := hv
        rw [Pi.smul_apply, hu0]; simp
  · exact ⟨w, hw, hw1, fun u hu => (hU u).1 hu⟩
  · exact (not_squareCoordinates (P := Q₀) rfl hXY).elim

end LinearConstraintsConnectedFibresAllDrawings
