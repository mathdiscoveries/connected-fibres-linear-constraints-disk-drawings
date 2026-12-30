/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Polygon
public import LinearConstraintsConnectedFibresAllDrawings.Boost
public import LinearConstraintsConnectedFibresAllDrawings.Tilt

/-!
# Retargeting by boundary weights

Fix `P` and `L` in one of the four cases of condition (d). Given are positive weights on the
boundary points for each of the `k` means, and a target in `constraintBase P L`. Positive factors
for the boundary points are chosen, continuously in the weights and the target, so that `L` takes
the target value at the new weighted means. The factors are all one when it already does so without
a change.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

/-! ### The constraints and the row space -/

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

/-- This passes from the values of `L` to the values of the functionals in its row space. -/
theorem exists_functional {k s : ℕ} (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) {u : Fin k → Plane}
    (hu : u ∈ rowSpace L) :
    ∃ g : (Fin s → ℝ) → ℝ, Continuous g ∧ ∀ z, ∑ l, inner ℝ (u l) (z l) = g (L z) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    exact ⟨fun y => y a, continuous_apply a, fun z => coefficientTuple_spec L a z⟩
  | zero => exact ⟨0, continuous_const, fun z => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨g, hg, h1⟩ := hu
    obtain ⟨g', hg', h2⟩ := hv
    refine ⟨fun y => g y + g' y, hg.add hg', fun z => ?_⟩
    simp only [← h1, ← h2, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
  | smul c u _ hu =>
    obtain ⟨g, hg, h1⟩ := hu
    refine ⟨fun y => c * g y, continuous_const.mul hg, fun z => ?_⟩
    simp only [← h1, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem eq_of_rowSpace {k s : ℕ} (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) {y y' : Fin k → Plane}
    (h : ∀ u ∈ rowSpace L, ∑ l, inner ℝ (u l) (y l) = ∑ l, inner ℝ (u l) (y' l)) : L y = L y' := by
  funext a
  rw [← coefficientTuple_spec, ← coefficientTuple_spec]
  exact h _ (Submodule.subset_span ⟨a, rfl⟩)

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

theorem affine_eq (X : Plane →ᵃ[ℝ] ℝ) (p : Plane) : X p = inner ℝ (linearPart X) p + X 0 := by
  have := linearPart_spec X p 0
  rw [sub_zero] at this
  linarith

/-! ### Weighted means of the boundary points -/

variable {P : MarkedConvexPolygon}

/-- The mean of the boundary points with weights proportional to `h b * t b`. -/
def wmean (P : MarkedConvexPolygon) (h t : Fin P.m → ℝ) : Plane :=
  (∑ b, h b * t b)⁻¹ • ∑ b, (h b * t b) • P.p b

theorem univ_nonempty_boundary (P : MarkedConvexPolygon) :
    (Finset.univ : Finset (Fin P.m)).Nonempty :=
  ⟨⟨0, by have := P.three_le; omega⟩, Finset.mem_univ _⟩

theorem mass_pos {h t : Fin P.m → ℝ} (h0 : ∀ b, 0 < h b) (t0 : ∀ b, 0 < t b) :
    0 < ∑ b, h b * t b :=
  Finset.sum_pos (fun b _ => mul_pos (h0 b) (t0 b)) (univ_nonempty_boundary P)

theorem inner_wmean (u : Plane) (h t : Fin P.m → ℝ) :
    inner ℝ u (wmean P h t) = (∑ b, h b * t b * inner ℝ u (P.p b)) / ∑ b, h b * t b := by
  rw [wmean, inner_smul_right, inner_sum, div_eq_inv_mul]
  simp only [inner_smul_right]

theorem affine_wmean (X : Plane →ᵃ[ℝ] ℝ) {h t : Fin P.m → ℝ} (h0 : ∀ b, 0 < h b)
    (t0 : ∀ b, 0 < t b) :
    X (wmean P h t) = (∑ b, h b * t b * X (P.p b)) / ∑ b, h b * t b := by
  have hS := (mass_pos h0 t0).ne'
  rw [affine_eq, inner_wmean, div_add' _ _ _ hS]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [affine_eq X (P.p b)]; ring

theorem wmean_mem {h t : Fin P.m → ℝ} (h0 : ∀ b, 0 < h b) (t0 : ∀ b, 0 < t b) :
    wmean P h t ∈ interior P.carrier := by
  have hS := mass_pos h0 t0
  have : wmean P h t = ∑ b, ((h b * t b) / ∑ b, h b * t b) • P.p b := by
    rw [wmean, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_smul, div_eq_inv_mul]
  rw [this]
  exact P.mem_interior_of_pos (fun b => div_pos (mul_pos (h0 b) (t0 b)) hS)
    (by rw [← Finset.sum_div, div_self hS.ne'])

/-- Added mass at two boundary points. -/
theorem sum_added (h t : Fin P.m → ℝ) (c₀ c₁ : Fin P.m) (d e : ℝ) (φ : Fin P.m → ℝ) :
    ∑ b, h b * (t b + (Pi.single c₀ d : Fin P.m → ℝ) b + (Pi.single c₁ e : Fin P.m → ℝ) b) * φ b =
      ∑ b, h b * t b * φ b + h c₀ * d * φ c₀ + h c₁ * e * φ c₁ := by
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single c₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_single c₁ (fun b _ hb => by simp [hb]) (by simp)]
    simp

section

variable {κ : Type*} [Fintype κ] {Z : Type*} [TopologicalSpace Z] {h : κ → Z → Fin P.m → ℝ}
  (hc : ∀ l, Continuous (h l)) (h0 : ∀ l z b, 0 < h l z b)
include hc h0

theorem continuous_mass {t : Z → Fin P.m → ℝ} (tc : Continuous t) (φ : Fin P.m → ℝ) (l : κ) :
    Continuous fun z => ∑ b, h l z b * t z b * φ b :=
  continuous_finsetSum _ fun b _ => (((continuous_apply b).comp (hc l)).mul
    ((continuous_apply b).comp tc)).mul continuous_const

theorem continuous_mass' {t : Z → Fin P.m → ℝ} (tc : Continuous t) (l : κ) :
    Continuous fun z => ∑ b, h l z b * t z b :=
  continuous_finsetSum _ fun b _ => ((continuous_apply b).comp (hc l)).mul
    ((continuous_apply b).comp tc)

theorem continuous_wmean {t : Z → Fin P.m → ℝ} (tc : Continuous t) (t0 : ∀ z b, 0 < t z b) (l : κ) :
    Continuous fun z => wmean P (h l z) (t z) :=
  ((continuous_mass' hc h0 tc l).inv₀ fun z => (mass_pos (h0 l z) (t0 z)).ne').smul
    (continuous_finsetSum _ fun b _ => (((continuous_apply b).comp (hc l)).mul
      ((continuous_apply b).comp tc)).smul continuous_const)

/-- Raising the mean of one coordinate while keeping the mean of the other one. -/
theorem raise_box {X Y : Plane →ᵃ[ℝ] ℝ} (hX : ∀ b, X (P.p b) ≤ 1)
    (hY : ∀ b, 0 ≤ Y (P.p b) ∧ Y (P.p b) ≤ 1) {c₀ c₁ c₂ : Fin P.m} (x₀ : X (P.p c₀) = 1)
    (y₀ : Y (P.p c₀) = 0) (x₁ : X (P.p c₁) = 1) (y₁ : Y (P.p c₁) = 1) (x₂ : X (P.p c₂) < 1)
    {a b : κ → ℝ} (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) (ha1 : ∑ l, a l = 1)
    (hb1 : ∑ l, b l = 1) {t : Z → Fin P.m → ℝ} (tc : Continuous t) (t0 : ∀ z b, 0 < t z b)
    {α : Z → ℝ} (hα : Continuous α) (hα1 : ∀ z, α z < 1)
    (hle : ∀ z, ∑ l, a l * X (wmean P (h l z) (t z)) ≤ α z) :
    ∃ t' : Z → Fin P.m → ℝ, Continuous t' ∧ (∀ z b, 0 < t' z b) ∧
      (∀ z, ∑ l, a l * X (wmean P (h l z) (t' z)) = α z) ∧
      (∀ z, ∑ l, b l * Y (wmean P (h l z) (t' z)) = ∑ l, b l * Y (wmean P (h l z) (t z))) ∧
      ∀ z, ∑ l, a l * X (wmean P (h l z) (t z)) = α z → t' z = t z := by
  have pos : ∀ l z b, 0 < h l z b * t z b := fun l z b => mul_pos (h0 l z b) (t0 z b)
  have one : ∀ l z, ∑ b, h l z b * t z b * 1 = ∑ b, h l z b * t z b := fun l z => by simp
  have hXm : ∀ l z, X (wmean P (h l z) (t z)) =
      (∑ b, h l z b * t z b * X (P.p b)) / ∑ b, h l z b * t z b := fun l z =>
    affine_wmean X (h0 l z) (t0 z)
  have hYm : ∀ l z, Y (wmean P (h l z) (t z)) =
      (∑ b, h l z b * t z b * Y (P.p b)) / ∑ b, h l z b * t z b := fun l z =>
    affine_wmean Y (h0 l z) (t0 z)
  simp only [hXm] at hle
  obtain ⟨d, e, dc, ec, d0, e0, h1, h2, h3⟩ := exists_step ha hb ha1 hb1
    (N := fun l z => ∑ b, h l z b * t z b * X (P.p b))
    (M := fun l z => ∑ b, h l z b * t z b * Y (P.p b))
    (S := fun l z => ∑ b, h l z b * t z b) (g := fun l z => h l z c₀) (h := fun l z => h l z c₁)
    (fun l => continuous_mass hc h0 tc _ l) (fun l => continuous_mass hc h0 tc _ l)
    (fun l => continuous_mass' hc h0 tc l) (fun l => (continuous_apply c₀).comp (hc l))
    (fun l => (continuous_apply c₁).comp (hc l)) hα
    (fun l z => by
      rw [← one]
      refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hX b) (pos l z b).le)
        ⟨c₂, Finset.mem_univ _, mul_lt_mul_of_pos_left x₂ (pos l z c₂)⟩)
    (fun l z => Finset.sum_pos' (fun b _ => mul_nonneg (pos l z b).le (hY b).1)
      ⟨c₁, Finset.mem_univ _, by rw [y₁, mul_one]; exact pos l z c₁⟩)
    (fun l z => by
      rw [← one]
      refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hY b).2 (pos l z b).le)
        ⟨c₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (by rw [y₀]; exact one_pos) (pos l z c₀)⟩)
    (fun l z => h0 l z c₀) (fun l z => h0 l z c₁) hα1 hle
  let t' : Z → Fin P.m → ℝ := fun z b =>
    t z b + (Pi.single c₀ (d z) : Fin P.m → ℝ) b + (Pi.single c₁ (e z) : Fin P.m → ℝ) b
  have sing : ∀ (c b : Fin P.m) (r : ℝ), 0 ≤ r → 0 ≤ (Pi.single c r : Fin P.m → ℝ) b := by
    intro c b r hr
    by_cases hb : b = c
    · subst hb; simpa
    · simp [hb]
  have singc : ∀ (c b : Fin P.m) (r : Z → ℝ), Continuous r →
      Continuous fun z => (Pi.single c (r z) : Fin P.m → ℝ) b := by
    intro c b r hr
    by_cases hb : b = c
    · subst hb; simpa using hr
    · simp only [Pi.single_eq_of_ne hb]; exact continuous_const
  have t0' : ∀ z b, 0 < t' z b := fun z b => by
    have := t0 z b; have := sing c₀ b _ (d0 z); have := sing c₁ b _ (e0 z)
    simp only [t']; linarith
  have mass : ∀ l z, ∑ b, h l z b * t' z b =
      ∑ b, h l z b * t z b + h l z c₀ * d z + h l z c₁ * e z := fun l z => by
    have := sum_added (h l z) (t z) c₀ c₁ (d z) (e z) fun _ => 1
    simpa only [mul_one] using this
  refine ⟨t', continuous_pi fun b => ?_, t0', fun z => ?_, fun z => ?_, fun z hz => ?_⟩
  · exact (((continuous_apply b).comp tc).add (singc c₀ b d dc)).add (singc c₁ b e ec)
  · rw [← h1 z]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [affine_wmean X (h0 l z) (t0' z), mass]
    simp only [t', sum_added, x₀, x₁, mul_one]
  · simp only [hYm]
    rw [← h2 z]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [affine_wmean Y (h0 l z) (t0' z), mass]
    simp only [t', sum_added, y₀, y₁, mul_one, mul_zero, add_zero]
  · simp only [hXm] at hz
    obtain ⟨hd, he⟩ := h3 z hz
    funext b
    simp only [t', hd, he, Pi.single_zero, Pi.zero_apply, add_zero]

theorem box_corner {X Y : Plane →ᵃ[ℝ] ℝ} (hXY : SquareCoordinates P X Y) {x y : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : ∃ c, X (P.p c) = x ∧ Y (P.p c) = y := by
  have hmem : (x, y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  obtain ⟨p, hp, hpe⟩ := hXY.surjOn hmem
  obtain ⟨s, s0, s1, rfl⟩ := P.mem_carrier_iff.1 hp
  have hb : ∀ b, X (P.p b) ∈ Icc (0 : ℝ) 1 ∧ Y (P.p b) ∈ Icc (0 : ℝ) 1 := fun b =>
    hXY.mapsTo (P.p_mem b)
  have comb : ∀ X : Plane →ᵃ[ℝ] ℝ, X (∑ q, s q • P.p q) = ∑ q, s q * X (P.p q) := by
    intro X
    rw [affine_eq, inner_sum]
    simp only [inner_smul_right, affine_eq X (P.p _), mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, s1, one_mul]
  have ext : ∀ (X : Plane →ᵃ[ℝ] ℝ) (x : ℝ), (∀ b, X (P.p b) ∈ Icc (0 : ℝ) 1) → (x = 0 ∨ x = 1) →
      X (∑ q, s q • P.p q) = x → ∀ b, 0 < s b → X (P.p b) = x := by
    intro X x hX hx he b hbs
    rw [comb] at he
    rcases hx with rfl | rfl
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (s0 b) (hX b).1).1 he b
        (Finset.mem_univ b)
      exact (mul_eq_zero.1 this).resolve_left hbs.ne'
    · have h2 : ∑ q, s q * (1 - X (P.p q)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_one, s1, he, sub_self]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (s0 b) (sub_nonneg.2 (hX b).2)).1 h2 b (Finset.mem_univ b)
      linarith [(mul_eq_zero.1 this).resolve_left hbs.ne']
  obtain ⟨b, hbs⟩ : ∃ b, 0 < s b := by
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos fun b (_ : b ∈ Finset.univ) => hno b
    linarith
  have e1 : X (∑ q, s q • P.p q) = x := congrArg Prod.fst hpe
  have e2 : Y (∑ q, s q • P.p q) = y := congrArg Prod.snd hpe
  exact ⟨b, ext X x (fun b => (hb b).1) hx e1 b hbs, ext Y y (fun b => (hb b).2) hy e2 b hbs⟩

/-- **Retargeting in a parallelogram.** The weighted first coordinate and the weighted second
coordinate of the means can be prescribed independently. -/
theorem box_retarget {X Y : Plane →ᵃ[ℝ] ℝ} (hXY : SquareCoordinates P X Y) {a b : κ → ℝ}
    (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) (ha1 : ∑ l, a l = 1) (hb1 : ∑ l, b l = 1)
    {α β : Z → ℝ} (hα : Continuous α) (hβ : Continuous β) (hα' : ∀ z, α z ∈ Ioo (0 : ℝ) 1)
    (hβ' : ∀ z, β z ∈ Ioo (0 : ℝ) 1) :
    ∃ t : Z → Fin P.m → ℝ, Continuous t ∧ (∀ z b, 0 < t z b) ∧
      (∀ z, ∑ l, a l * X (wmean P (h l z) (t z)) = α z) ∧
      (∀ z, ∑ l, b l * Y (wmean P (h l z) (t z)) = β z) ∧
      ∀ z, ∑ l, a l * X (wmean P (h l z) fun _ => 1) = α z →
        ∑ l, b l * Y (wmean P (h l z) fun _ => 1) = β z → t z = fun _ => 1 := by
  have hB : ∀ b, X (P.p b) ∈ Icc (0 : ℝ) 1 ∧ Y (P.p b) ∈ Icc (0 : ℝ) 1 := fun b =>
    hXY.mapsTo (P.p_mem b)
  obtain ⟨c00, x00, y00⟩ := box_corner hc h0 hXY (Or.inl rfl) (Or.inl rfl)
  obtain ⟨c10, x10, y10⟩ := box_corner hc h0 hXY (Or.inr rfl) (Or.inl rfl)
  obtain ⟨c01, x01, y01⟩ := box_corner hc h0 hXY (Or.inl rfl) (Or.inr rfl)
  obtain ⟨c11, x11, y11⟩ := box_corner hc h0 hXY (Or.inr rfl) (Or.inr rfl)
  let X' : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ Plane 1 - X
  let Y' : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ Plane 1 - Y
  have hX' : ∀ p, X' p = 1 - X p := fun p => by simp [X']
  have hY' : ∀ p, Y' p = 1 - Y p := fun p => by simp [Y']
  have flip : ∀ (a : κ → ℝ), ∑ l, a l = 1 → ∀ f : κ → ℝ, ∑ l, a l * (1 - f l) =
      1 - ∑ l, a l * f l := fun a ha1 f => by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one, ha1]
  have lt1 : ∀ (X : Plane →ᵃ[ℝ] ℝ), (∀ b, X (P.p b) ≤ 1) → (∃ b, X (P.p b) < 1) →
      ∀ (a : κ → ℝ), (∀ l, 0 ≤ a l) → ∑ l, a l = 1 → ∀ z,
      ∑ l, a l * X (wmean P (h l z) fun _ => 1) < 1 := by
    rintro X hX ⟨b, hb⟩ a ha ha1 z
    have hl : ∀ l, X (wmean P (h l z) fun _ => 1) < 1 := by
      intro l
      rw [affine_wmean X (h0 l z) (fun _ => one_pos),
        div_lt_one (mass_pos (h0 l z) fun _ => one_pos)]
      refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b, Finset.mem_univ _, ?_⟩
      · have := mul_le_mul_of_nonneg_left (hX b) (h0 l z b).le
        simpa using this
      · have := mul_lt_mul_of_pos_left hb (h0 l z b)
        simpa using this
    obtain ⟨l₀, hl₀⟩ : ∃ l, 0 < a l := by
      by_contra hno
      push Not at hno
      have := Finset.sum_nonpos fun l (_ : l ∈ Finset.univ) => hno l
      linarith
    refine lt_of_lt_of_eq (Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, ?_⟩) ha1
    · have := mul_le_mul_of_nonneg_left (hl l).le (ha l); linarith
    · have := mul_lt_mul_of_pos_left (hl l₀) hl₀; linarith
  have cont : ∀ (X : Plane →ᵃ[ℝ] ℝ) (a : κ → ℝ) (t : Z → Fin P.m → ℝ), Continuous t →
      (∀ z b, 0 < t z b) → Continuous fun z => ∑ l, a l * X (wmean P (h l z) (t z)) := by
    intro X a t tc t0
    refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
    simp only [affine_eq X (wmean _ _ _)]
    exact (continuous_const.inner (continuous_wmean hc h0 tc t0 l)).add continuous_const
  have cone : Continuous fun (_ : Z) (_ : Fin P.m) => (1 : ℝ) := continuous_const
  -- raise and lower the first coordinate
  obtain ⟨t1, c1, p1, e1, f1, g1⟩ := raise_box hc h0 (X := X) (Y := Y) (fun b => (hB b).1.2)
    (fun b => (hB b).2) x10 y10 x11 y11 (by rw [x00]; exact one_pos) ha hb ha1 hb1 cone
    (fun _ _ => one_pos)
    (α := fun z => max (α z) (∑ l, a l * X (wmean P (h l z) fun _ => 1)))
    (hα.max (cont X a _ cone fun _ _ => one_pos))
    (fun z => max_lt (hα' z).2 (lt1 X (fun b => (hB b).1.2) ⟨c00, by rw [x00]; exact one_pos⟩ a ha
      ha1 z)) fun z => le_max_right _ _
  obtain ⟨t2, c2, p2, e2, f2, g2⟩ := raise_box hc h0 (X := X') (Y := Y)
    (fun b => by rw [hX']; linarith [(hB b).1.1]) (fun b => (hB b).2)
    (by rw [hX', x00, sub_zero]) y00 (by rw [hX', x01, sub_zero]) y01
    (show X' (P.p c10) < 1 by rw [hX', x10]; norm_num) ha hb ha1 hb1 c1 p1 (α := fun z => 1 - α z)
    (continuous_const.sub hα) (fun z => by linarith [(hα' z).1]) fun z => by
      simp only [hX']
      rw [flip a ha1, e1 z]
      linarith [le_max_left (α z) (∑ l, a l * X (wmean P (h l z) fun _ => 1))]
  simp only [hX'] at e2 g2
  simp only [flip a ha1] at e2 g2
  have lt2 : ∀ z, ∑ l, b l * Y (wmean P (h l z) (t2 z)) < 1 := fun z => by
    rw [f2, f1]
    exact lt1 Y (fun b => (hB b).2.2) ⟨c00, by rw [y00]; exact one_pos⟩ b hb hb1 z
  -- raise and lower the second coordinate
  obtain ⟨t3, c3, p3, e3, f3, g3⟩ := raise_box hc h0 (X := Y) (Y := X) (fun b => (hB b).2.2)
    (fun b => (hB b).1) y01 x01 y11 x11 (by rw [y00]; exact one_pos) hb ha hb1 ha1 c2 p2
    (α := fun z => max (β z) (∑ l, b l * Y (wmean P (h l z) (t2 z))))
    (hβ.max (cont Y b _ c2 p2)) (fun z => max_lt (hβ' z).2 (lt2 z)) fun z => le_max_right _ _
  obtain ⟨t4, c4, p4, e4, f4, g4⟩ := raise_box hc h0 (X := Y') (Y := X)
    (fun b => by rw [hY']; linarith [(hB b).2.1]) (fun b => (hB b).1)
    (by rw [hY', y00, sub_zero]) x00 (by rw [hY', y10, sub_zero]) x10
    (show Y' (P.p c01) < 1 by rw [hY', y01]; norm_num) hb ha hb1 ha1 c3 p3 (α := fun z => 1 - β z)
    (continuous_const.sub hβ) (fun z => by linarith [(hβ' z).1]) fun z => by
      simp only [hY']
      rw [flip b hb1, e3 z]
      linarith [le_max_left (β z) (∑ l, b l * Y (wmean P (h l z) (t2 z)))]
  simp only [hY'] at e4 g4
  simp only [flip b hb1] at e4 g4
  refine ⟨t4, c4, p4, fun z => ?_, fun z => by linarith [e4 z], fun z h1 h2 => ?_⟩
  · rw [f4, f3]; linarith [e2 z]
  · have r1 : t1 z = fun _ => 1 := g1 z (by rw [h1, max_self])
    have r2 : t2 z = fun _ => 1 := by rw [g2 z (by rw [r1, h1]), r1]
    have r3 : t3 z = fun _ => 1 := by rw [g3 z (by rw [r2, h2, max_self]), r2]
    rw [g4 z (by rw [r3, h2]), r3]

/-- Raising the value of `∑ ⟨u_l, ·⟩` with mass at a common maximal point. -/
theorem raise_line {u : κ → Plane} (hu : ∃ l, u l ≠ 0) {c₀ : Fin P.m}
    (hmax : ∀ l, u l ≠ 0 → P.p c₀ ∈ maxFace P (u l)) {t : Z → Fin P.m → ℝ} (tc : Continuous t)
    (t0 : ∀ z b, 0 < t z b) {γ : Z → ℝ} (hγ : Continuous γ)
    (hγ1 : ∀ z, γ z < ∑ l, inner ℝ (u l) (P.p c₀))
    (hle : ∀ z, ∑ l, inner ℝ (u l) (wmean P (h l z) (t z)) ≤ γ z) :
    ∃ t' : Z → Fin P.m → ℝ, Continuous t' ∧ (∀ z b, 0 < t' z b) ∧
      (∀ z, ∑ l, inner ℝ (u l) (wmean P (h l z) (t' z)) = γ z) ∧
      ∀ z, ∑ l, inner ℝ (u l) (wmean P (h l z) (t z)) = γ z → t' z = t z := by
  have pos : ∀ l z b, 0 < h l z b * t z b := fun l z b => mul_pos (h0 l z b) (t0 z b)
  have hge : ∀ l b, 0 ≤ inner ℝ (u l) (P.p c₀) - inner ℝ (u l) (P.p b) := fun l b => by
    by_cases hl : u l = 0
    · simp [hl]
    · exact sub_nonneg.2 ((hmax l hl).2 _ (P.p_mem b))
  -- values as a constant minus a sum of quotients
  have val : ∀ (l : κ) (z : Z) (t : Fin P.m → ℝ), (∀ b, 0 < t b) →
      inner ℝ (u l) (wmean P (h l z) t) = inner ℝ (u l) (P.p c₀) -
        (∑ b, h l z b * t b * (inner ℝ (u l) (P.p c₀) - inner ℝ (u l) (P.p b))) /
          ∑ b, h l z b * t b := by
    intro l z t t0
    have hS := (mass_pos (h0 l z) t0).ne'
    rw [inner_wmean, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib, div_eq_iff hS,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have sval : ∀ (z : Z) (t : Fin P.m → ℝ), (∀ b, 0 < t b) →
      ∑ l, inner ℝ (u l) (wmean P (h l z) t) = ∑ l, inner ℝ (u l) (P.p c₀) -
        ∑ l, (∑ b, h l z b * t b * (inner ℝ (u l) (P.p c₀) - inner ℝ (u l) (P.p b))) /
          ∑ b, h l z b * t b := by
    intro z t t0
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => val l z t t0
  obtain ⟨l₀, hl₀⟩ := hu
  have hlt : ∃ b, inner ℝ (u l₀) (P.p b) < inner ℝ (u l₀) (P.p c₀) := by
    by_contra hno
    push Not at hno
    have heq : ∀ b, aff (u l₀) (inner ℝ (u l₀) (P.p c₀)) (P.p b) = 0 := fun b => by
      have := hge l₀ b; have := hno b; simp only [aff]; linarith
    obtain ⟨i, j, l, hijl⟩ := P.not_collinear
    exact hl₀ (aff_eq_zero_of_three hijl (heq i) (heq j) (heq l)).1
  obtain ⟨d, dc, d0, h1, h2⟩ := exists_boost
    (K := fun l z => ∑ b, h l z b * t z b * (inner ℝ (u l) (P.p c₀) - inner ℝ (u l) (P.p b)))
    (S := fun l z => ∑ b, h l z b * t z b) (h := fun l z => h l z c₀)
    (c := fun z => ∑ l, inner ℝ (u l) (P.p c₀) - γ z)
    (fun l => continuous_mass hc h0 tc _ l) (fun l => continuous_mass' hc h0 tc l)
    (fun l => (continuous_apply c₀).comp (hc l)) (continuous_const.sub hγ)
    (fun l z => Finset.sum_nonneg fun b _ => mul_nonneg (pos l z b).le (hge l b))
    (fun z => by
      obtain ⟨b, hb⟩ := hlt
      exact ⟨l₀, Finset.sum_pos' (fun b _ => mul_nonneg (pos l₀ z b).le (hge l₀ b))
        ⟨b, Finset.mem_univ _, mul_pos (pos l₀ z b) (sub_pos.2 hb)⟩⟩)
    (fun l z => mass_pos (h0 l z) (t0 z)) (fun l z => h0 l z c₀)
    (fun z => sub_pos.2 (hγ1 z)) (fun z => by
      have := hle z
      rw [sval z _ (t0 z)] at this
      linarith)
  let t' : Z → Fin P.m → ℝ := fun z b =>
    t z b + (Pi.single c₀ (d z) : Fin P.m → ℝ) b + (Pi.single c₀ 0 : Fin P.m → ℝ) b
  have t0' : ∀ z b, 0 < t' z b := fun z b => by
    have := t0 z b
    have h3 : 0 ≤ (Pi.single c₀ (d z) : Fin P.m → ℝ) b := by
      by_cases hb : b = c₀
      · subst hb; simpa using d0 z
      · simp [hb]
    simp only [t', Pi.single_zero, Pi.zero_apply]; linarith
  have mass : ∀ l z, ∑ b, h l z b * t' z b = ∑ b, h l z b * t z b + h l z c₀ * d z := fun l z => by
    have := sum_added (h l z) (t z) c₀ c₀ (d z) 0 fun _ => 1
    simpa only [mul_one, mul_zero, add_zero] using this
  refine ⟨t', continuous_pi fun b => ?_, t0', fun z => ?_, fun z hz => ?_⟩
  · refine (((continuous_apply b).comp tc).add ?_).add continuous_const
    by_cases hb : b = c₀
    · subst hb; simpa using dc
    · simp only [Pi.single_eq_of_ne hb]; exact continuous_const
  · rw [sval z _ (t0' z), sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← h1 z]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mass]
    congr 1
    simp only [t', sum_added, sub_self, mul_zero, add_zero]
  · have := h2 z (by rw [← hz, sval z _ (t0 z)]; ring)
    funext b
    simp only [t', this, Pi.single_zero, Pi.zero_apply, add_zero]

/-- **Retargeting on a line.** -/
theorem line_retarget {u : κ → Plane} (hu : ∃ l, u l ≠ 0) {c₀ c₁ : Fin P.m}
    (hmax : ∀ l, u l ≠ 0 → P.p c₀ ∈ maxFace P (u l))
    (hmin : ∀ l, u l ≠ 0 → P.p c₁ ∈ maxFace P (-u l)) {γ : Z → ℝ} (hγ : Continuous γ)
    (hγ' : ∀ z, ∃ y : κ → Plane, (∀ l, y l ∈ interior P.carrier) ∧
      γ z = ∑ l, inner ℝ (u l) (y l)) :
    ∃ t : Z → Fin P.m → ℝ, Continuous t ∧ (∀ z b, 0 < t z b) ∧
      (∀ z, ∑ l, inner ℝ (u l) (wmean P (h l z) (t z)) = γ z) ∧
      ∀ z, ∑ l, inner ℝ (u l) (wmean P (h l z) fun _ => 1) = γ z → t z = fun _ => 1 := by
  -- interior points stay below the maximum
  have below : ∀ (u : κ → Plane) (c₀ : Fin P.m), (∃ l, u l ≠ 0) →
      (∀ l, u l ≠ 0 → P.p c₀ ∈ maxFace P (u l)) → ∀ y : κ → Plane,
      (∀ l, y l ∈ interior P.carrier) → ∑ l, inner ℝ (u l) (y l) < ∑ l, inner ℝ (u l) (P.p c₀) := by
    rintro u c₀ ⟨l₀, hl₀⟩ hmax y hy
    have key : ∀ l, u l ≠ 0 → inner ℝ (u l) (y l) < inner ℝ (u l) (P.p c₀) := by
      intro l hl
      have := aff_pos_of_interior (w := -u l) (c := -inner ℝ (u l) (P.p c₀)) (neg_ne_zero.2 hl)
        (A := P.carrier) (fun x hx => by
          have := (hmax l hl).2 x hx
          simp only [aff, inner_neg_left]; linarith) (hy l)
      simp only [aff, inner_neg_left] at this; linarith
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, key l₀ hl₀⟩
    by_cases hl : u l = 0
    · simp [hl]
    · exact (key l hl).le
  have cone : Continuous fun (_ : Z) (_ : Fin P.m) => (1 : ℝ) := continuous_const
  have hu' : ∃ l, (-u) l ≠ 0 := by
    obtain ⟨l, hl⟩ := hu; exact ⟨l, neg_ne_zero.2 hl⟩
  have hmin' : ∀ l, (-u) l ≠ 0 → P.p c₁ ∈ maxFace P ((-u) l) := fun l hl =>
    hmin l (neg_ne_zero.1 hl)
  have cont : Continuous fun z => ∑ l, inner ℝ (u l) (wmean P (h l z) fun _ => 1) :=
    continuous_finsetSum _ fun l _ => continuous_const.inner
      (continuous_wmean hc h0 cone (fun _ _ => one_pos) l)
  obtain ⟨t1, c1, p1, e1, g1⟩ := raise_line hc h0 hu hmax cone (fun _ _ => one_pos)
    (γ := fun z => max (γ z) (∑ l, inner ℝ (u l) (wmean P (h l z) fun _ => 1))) (hγ.max cont)
    (fun z => by
      obtain ⟨y, hy, hyγ⟩ := hγ' z
      refine max_lt (hyγ ▸ below u c₀ hu hmax y hy) (below u c₀ hu hmax _ fun l => ?_)
      exact wmean_mem (h0 l z) fun _ => one_pos) fun z => le_max_right _ _
  have flip : ∀ y : κ → Plane,
      ∑ l, inner ℝ ((-u) l) (y l) = -∑ l, inner ℝ (u l) (y l) := fun y => by
    simp only [Pi.neg_apply, inner_neg_left, Finset.sum_neg_distrib]
  obtain ⟨t2, c2, p2, e2, g2⟩ := raise_line hc h0 hu' hmin' c1 p1 (γ := fun z => -γ z) hγ.neg
    (fun z => by
      obtain ⟨y, hy, hyγ⟩ := hγ' z
      have := below (-u) c₁ hu' hmin' y hy
      rw [hyγ, ← flip y]; exact this)
    (fun z => by
      rw [flip, e1 z]
      exact neg_le_neg (le_max_left _ _))
  refine ⟨t2, c2, p2, fun z => ?_, fun z hz => ?_⟩
  · have := e2 z
    rw [flip] at this
    linarith
  · have r1 : t1 z = fun _ => 1 := g1 z (by rw [hz, max_self])
    rw [g2 z (by rw [flip, r1, hz]), r1]

/-- **Retargeting of the weighted centre.** -/
theorem centre_retarget {w : κ → ℝ} (hw : ∀ l, 0 ≤ w l) (hw1 : ∑ l, w l = 1) {γ : Z → Plane}
    (hγ : Continuous γ) (hγ' : ∀ z, γ z ∈ interior P.carrier) :
    ∃ t : Z → Fin P.m → ℝ, Continuous t ∧ (∀ z b, 0 < t z b) ∧
      (∀ z, ∑ l, w l • wmean P (h l z) (t z) = γ z) ∧
      ∀ z, ∑ l, w l • wmean P (h l z) (fun _ => 1) = γ z → t z = fun _ => 1 := by
  have : Nonempty (Fin P.m) := ⟨⟨0, by have := P.three_le; omega⟩⟩
  obtain ⟨W, hW, hW0, hWu⟩ := exists_tilt (Z := Z) hw hw1 (h := h) (y := fun z b => P.p b - γ z)
    hc h0 (continuous_pi fun b => continuous_const.sub hγ) (fun z v hv => by
      by_contra hno
      push Not at hno
      have := aff_pos_of_interior (w := -v) (c := -inner ℝ v (γ z)) (neg_ne_zero.2 hv)
        (A := P.carrier) (fun x hx => by
          obtain ⟨s, s0, s1, rfl⟩ := P.mem_carrier_iff.1 hx
          rw [aff_sum _ _ _ s1]
          refine Finset.sum_nonneg fun b _ => mul_nonneg (s0 b) ?_
          have := hno b
          rw [inner_sub_right] at this
          simp only [aff, inner_neg_left]; linarith) (hγ' z)
      simp [aff] at this)
  -- the tilted mean is the mean with exponential weights
  have key : ∀ l z v, expMean (h l z) (fun b => P.p b - γ z) v =
      wmean P (h l z) (fun b => Real.exp (inner ℝ v (P.p b - γ z))) - γ z := by
    intro l z v
    have hS := mass_pos (P := P) (h0 l z) (t := fun b => Real.exp (inner ℝ v (P.p b - γ z)))
      fun b => Real.exp_pos _
    simp only [expMean, expSum, wmean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [inv_smul_smul₀ hS.ne']
  have sumw : ∀ (y : κ → Plane) (g : Plane), ∑ l, w l • (y l - g) = ∑ l, w l • y l - g :=
    fun y g => by simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  refine ⟨fun z b => Real.exp (inner ℝ (W z) (P.p b - γ z)), continuous_pi fun b =>
    Real.continuous_exp.comp (hW.inner (continuous_const.sub hγ)), fun _ _ => Real.exp_pos _,
    fun z => ?_, fun z hz => ?_⟩
  · have := hW0 z
    simp only [key] at this
    rw [sumw, sub_eq_zero] at this
    exact this
  · have : (0 : Plane) = W z := hWu z 0 (by
      simp only [key, inner_zero_left, Real.exp_zero]
      rw [sumw, hz, sub_self])
    simp [← this]

end

/-- **Retargeting.** Fix `P` and `L` in one of the four cases of condition (d). For continuous
families of positive weights `h` and of targets `γ` in `constraintBase P L`, there is a continuous
family of positive factors of the boundary points for which `L` takes the target value at the means.
The factors are all one where this is so without a change. -/
theorem exists_retarget {k s : ℕ} {L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)}
    (hd : FourCases P (rowSpace L)) {Z : Type*} [TopologicalSpace Z]
    {h : Fin k → Z → Fin P.m → ℝ} (hc : ∀ l, Continuous (h l)) (h0 : ∀ l z b, 0 < h l z b)
    {γ : Z → Fin s → ℝ} (hγ : Continuous γ) (hγ' : ∀ z, γ z ∈ constraintBase P L) :
    ∃ t : Z → Fin P.m → ℝ, Continuous t ∧ (∀ z b, 0 < t z b) ∧
      (∀ z, L (fun l => wmean P (h l z) (t z)) = γ z) ∧
      ∀ z, L (fun l => wmean P (h l z) fun _ => 1) = γ z → t z = fun _ => 1 := by
  choose y hy hyγ using hγ'
  rcases hd with hd | ⟨-, u, hU, ⟨p, hpP, hp⟩, q, hqP, hq⟩ | ⟨-, w, hw, hw1, hU⟩ |
    ⟨-, X, Y, hXY, a, b, ha, hb, ha1, hb1, hU⟩
  · -- the zero map
    have hU : rowSpace L = ⊥ := Submodule.finrank_eq_zero.1 hd
    refine ⟨fun _ _ => 1, continuous_const, fun _ _ => one_pos, fun z => ?_, fun _ _ => rfl⟩
    rw [← hyγ z]
    refine eq_of_rowSpace L fun u hu => ?_
    rw [hU, Submodule.mem_bot] at hu
    simp [hu]
  · by_cases hu0 : ∃ l, u l ≠ 0
    swap
    · push Not at hu0
      refine ⟨fun _ _ => 1, continuous_const, fun _ _ => one_pos, fun z => ?_, fun _ _ => rfl⟩
      rw [← hyγ z]
      refine eq_of_rowSpace L fun v hv => ?_
      rw [hU, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      simp [hu0]
    -- a listed point in the common face
    have listed : ∀ (u : Fin k → Plane) (p : Plane), p ∈ P.carrier →
        (∀ l, u l ≠ 0 → p ∈ maxFace P (u l)) → ∃ c, ∀ l, u l ≠ 0 → P.p c ∈ maxFace P (u l) := by
      intro u p hpP hp
      obtain ⟨r, r0, r1, rfl⟩ := P.mem_carrier_iff.1 hpP
      obtain ⟨c, hcr⟩ : ∃ c, 0 < r c := by
        by_contra hno
        push Not at hno
        have := Finset.sum_nonpos fun b (_ : b ∈ Finset.univ) => hno b
        linarith
      refine ⟨c, fun l hl => ⟨P.p_mem c, fun x hx => ?_⟩⟩
      have h1 := (hp l hl).2
      have h2 : ∑ b, r b * (inner ℝ (u l) (∑ q, r q • P.p q) - inner ℝ (u l) (P.p b)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, r1, one_mul]
        rw [inner_sum]
        simp only [inner_smul_right, sub_self]
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (r0 b) (sub_nonneg.2 (h1 _ (P.p_mem b)))).1 h2 c (Finset.mem_univ c)
      have h4 := (mul_eq_zero.1 h3).resolve_left hcr.ne'
      have := h1 x hx
      linarith
    obtain ⟨c₀, hc₀⟩ := listed u p hpP hp
    obtain ⟨c₁, hc₁⟩ := listed (-u) q hqP fun l hl => hq l (neg_ne_zero.1 hl)
    have huU : u ∈ rowSpace L := by rw [hU]; exact Submodule.mem_span_singleton_self u
    obtain ⟨g, gc, hg⟩ := exists_functional L huU
    obtain ⟨t, tc, t0, ht, ht1⟩ := line_retarget hc h0 hu0 hc₀
      (fun l hl => hc₁ l (neg_ne_zero.2 hl)) (γ := fun z => g (γ z)) (gc.comp hγ)
      (fun z => ⟨y z, hy z, by rw [hg, hyγ]⟩)
    refine ⟨t, tc, t0, fun z => ?_, fun z hz => ht1 z (by rw [hg, hz])⟩
    rw [← hyγ z]
    refine eq_of_rowSpace L fun v hv => ?_
    rw [hU, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
    rw [ht z, hg, hyγ]
  · -- the weighted centre
    have hcoord : ∀ c : Fin 2, ∃ g : (Fin s → ℝ) → ℝ, Continuous g ∧
        ∀ z : Fin k → Plane, (∑ l, w l • z l) c = g (L z) := by
      intro c
      obtain ⟨g, gc, hg⟩ := exists_functional L ((hU fun l => w l • EuclideanSpace.single c 1).2
        ⟨EuclideanSpace.single c 1, fun l => rfl⟩)
      refine ⟨g, gc, fun z => ?_⟩
      rw [← hg]
      simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
    choose g gc hg using hcoord
    let τ : Z → Plane := fun z => ∑ l, w l • y z l
    have hτ : Continuous τ := by
      have : τ = fun z => WithLp.toLp 2 fun c => g c (γ z) := by
        funext z
        ext c
        rw [← hyγ z]
        exact hg c _
      rw [this]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => (gc c).comp hγ)
    obtain ⟨t, tc, t0, ht, ht1⟩ := centre_retarget hc h0 hw hw1 hτ fun z =>
      P.convex.interior.sum_mem (fun l _ => hw l) hw1 fun l _ => hy z l
    refine ⟨t, tc, t0, fun z => ?_, fun z hz => ht1 z ?_⟩
    · rw [← hyγ z]
      refine eq_of_rowSpace L fun v hv => ?_
      obtain ⟨v₀, hv₀⟩ := (hU v).1 hv
      have e : ∀ y : Fin k → Plane, ∑ l, inner ℝ (v l) (y l) = inner ℝ v₀ (∑ l, w l • y l) := by
        intro y
        rw [inner_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [hv₀, real_inner_smul_left, inner_smul_right]
      rw [e, e, ht z]
    · ext c
      rw [hg c, hz, ← hyγ z, ← hg c]
  · -- the parallelogram
    have hξ : (fun l => a l • linearPart X) ∈ rowSpace L := (hU _).2 ⟨1, 0, fun l => by simp⟩
    have hη : (fun l => b l • linearPart Y) ∈ rowSpace L := (hU _).2 ⟨0, 1, fun l => by simp⟩
    obtain ⟨g, gc, hg⟩ := exists_functional L hξ
    obtain ⟨g', gc', hg'⟩ := exists_functional L hη
    have conv : ∀ (X : Plane →ᵃ[ℝ] ℝ) (a : Fin k → ℝ), ∑ l, a l = 1 → ∀ y : Fin k → Plane,
        ∑ l, a l * X (y l) = ∑ l, inner ℝ (a l • linearPart X) (y l) + X 0 := by
      intro X a ha1 y
      simp only [affine_eq X (y _), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ha1, one_mul,
        real_inner_smul_left]
    -- coordinates of interior points
    have inside : ∀ X : Plane →ᵃ[ℝ] ℝ, (∀ b, X (P.p b) ∈ Icc (0 : ℝ) 1) →
        (∃ c, X (P.p c) = 0) → (∃ c, X (P.p c) = 1) → ∀ p ∈ interior P.carrier,
        X p ∈ Ioo (0 : ℝ) 1 := by
      rintro X hX ⟨c, hc⟩ ⟨c', hc'⟩ p hp
      have hne : linearPart X ≠ 0 := fun h => by
        have h1 := affine_eq X (P.p c)
        have h2 := affine_eq X (P.p c')
        rw [h, inner_zero_left] at h1 h2
        linarith
      have hP : ∀ x ∈ P.carrier, X x ∈ Icc (0 : ℝ) 1 := by
        intro x hx
        obtain ⟨r, r0, r1, rfl⟩ := P.mem_carrier_iff.1 hx
        have : X (∑ q, r q • P.p q) = ∑ q, r q * X (P.p q) := by
          rw [affine_eq, inner_sum]
          simp only [inner_smul_right, affine_eq X (P.p _), mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul, r1, one_mul]
        rw [this]
        refine ⟨Finset.sum_nonneg fun b _ => mul_nonneg (r0 b) (hX b).1, ?_⟩
        rw [← r1]
        exact Finset.sum_le_sum fun b _ => by
          have := mul_le_mul_of_nonneg_left (hX b).2 (r0 b); linarith
      constructor
      · have := aff_pos_of_interior (c := -X 0) hne (A := P.carrier) (fun x hx => by
          have := (hP x hx).1; rw [affine_eq] at this; simp only [aff]; linarith) hp
        rw [affine_eq]; simp only [aff] at this; linarith
      · have := aff_pos_of_interior (w := -linearPart X) (c := X 0 - 1) (neg_ne_zero.2 hne)
          (A := P.carrier) (fun x hx => by
          have := (hP x hx).2; rw [affine_eq] at this
          simp only [aff, inner_neg_left]; linarith) hp
        rw [affine_eq]; simp only [aff, inner_neg_left] at this; linarith
    have hB : ∀ b, X (P.p b) ∈ Icc (0 : ℝ) 1 ∧ Y (P.p b) ∈ Icc (0 : ℝ) 1 := fun b =>
      hXY.mapsTo (P.p_mem b)
    obtain ⟨c00, x00, y00⟩ := box_corner hc h0 hXY (Or.inl rfl) (Or.inl rfl)
    obtain ⟨c11, x11, y11⟩ := box_corner hc h0 hXY (Or.inr rfl) (Or.inr rfl)
    have mean : ∀ (X : Plane →ᵃ[ℝ] ℝ) (a : Fin k → ℝ), (∀ l, 0 ≤ a l) → ∑ l, a l = 1 →
        (∀ p ∈ interior P.carrier, X p ∈ Ioo (0 : ℝ) 1) → ∀ z,
        ∑ l, a l * X (y z l) ∈ Ioo (0 : ℝ) 1 := fun X a ha ha1 hX z =>
      (convex_Ioo (0 : ℝ) 1).sum_mem (fun l _ => ha l) ha1 fun l _ => hX _ (hy z l)
    have hXi := inside X (fun b => (hB b).1) ⟨c00, x00⟩ ⟨c11, x11⟩
    have hYi := inside Y (fun b => (hB b).2) ⟨c00, y00⟩ ⟨c11, y11⟩
    have eα : ∀ z, g (γ z) + X 0 = ∑ l, a l * X (y z l) := fun z => by
      rw [conv X a ha1, hg, hyγ]
    have eβ : ∀ z, g' (γ z) + Y 0 = ∑ l, b l * Y (y z l) := fun z => by
      rw [conv Y b hb1, hg', hyγ]
    obtain ⟨t, tc, t0, ht, ht', ht1⟩ := box_retarget hc h0 hXY ha hb ha1 hb1
      (α := fun z => g (γ z) + X 0) (β := fun z => g' (γ z) + Y 0)
      ((gc.comp hγ).add continuous_const) ((gc'.comp hγ).add continuous_const)
      (fun z => by simp only [eα]; exact mean X a ha ha1 hXi z)
      (fun z => by simp only [eβ]; exact mean Y b hb hb1 hYi z)
    refine ⟨t, tc, t0, fun z => ?_, fun z hz => ht1 z ?_ ?_⟩
    · rw [← hyγ z]
      refine eq_of_rowSpace L fun v hv => ?_
      obtain ⟨σ, τ, hv⟩ := (hU v).1 hv
      have e1 := ht z
      have e2 := ht' z
      rw [conv X a ha1, add_left_inj] at e1
      rw [conv Y b hb1, add_left_inj] at e2
      have e : ∀ y : Fin k → Plane, ∑ l, inner ℝ (v l) (y l) =
          σ * ∑ l, inner ℝ (a l • linearPart X) (y l) +
            τ * ∑ l, inner ℝ (b l • linearPart Y) (y l) := by
        intro y
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hv, inner_add_left]
        simp only [real_inner_smul_left]; ring
      rw [e, e, e1, e2, hg, hg', hyγ]
    · rw [conv X a ha1, hg, hz]
    · rw [conv Y b hb1, hg', hz]

end LinearConstraintsConnectedFibresAllDrawings
