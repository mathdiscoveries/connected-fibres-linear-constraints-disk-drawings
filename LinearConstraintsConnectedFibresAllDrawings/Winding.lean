/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Fibres
public import LinearConstraintsConnectedFibresAllDrawings.Faces
public import LinearConstraintsConnectedFibresAllDrawings.Angle

/-!
# The winding function

For two different distinguished vertices there is a guide path with fewer steps than there are
interior vertices. Fix an angle `α₀`, and for each boundary point `b` the angle `β b` of the outward
unit normal of a side that contains it. Let `𝒢` be the set of directed drawings for `unitVector α₀`.
The winding functions of the guide paths for these choices are continuous on `𝒢` and have integer
values, two of them differ by a constant, and each takes on `𝒢` at most as many values as there are
interior vertices.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter
open scoped Real

/-! ### Angles -/

theorem toC_unitVector (θ : ℝ) : toC (unitVector θ) = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [toC, unitVector, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem unitVector_ne (θ : ℝ) : unitVector θ ≠ 0 := by
  intro h
  have h1 := toC_unitVector θ
  have h2 : toC (unitVector θ) = 0 := by rw [h]; apply Complex.ext <;> simp [toC]
  rw [h2] at h1
  exact Complex.exp_ne_zero _ h1.symm

theorem dirC_unitVector (θ : ℝ) : dirC (unitVector θ) = Complex.exp (θ * Complex.I) := by
  rw [dirC, toC_unitVector, Complex.norm_exp_ofReal_mul_I]; simp

theorem norm_eq (a : Plane) : ‖toC a‖ = ‖a‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
  simp [toC, Fin.sum_univ_two, sq]

theorem exists_unitVector {v : Plane} (hv : v ≠ 0) :
    ∃ (θ : ℝ) (c : ℝ), 0 < c ∧ unitVector θ = c • v := by
  have h := Complex.norm_mul_exp_arg_mul_I (toC v)
  have hn : 0 < ‖toC v‖ := norm_pos_iff.2 (toC_ne hv)
  refine ⟨Complex.arg (toC v), ‖toC v‖⁻¹, inv_pos.2 hn, ?_⟩
  have h1 := toC_unitVector (Complex.arg (toC v))
  have h2 : toC (unitVector (Complex.arg (toC v))) = ((‖toC v‖⁻¹ : ℝ) : ℂ) * toC v := by
    rw [h1, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hn.ne')]
    exact h
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  rw [Complex.re_ofReal_mul] at h3
  rw [Complex.im_ofReal_mul] at h4
  exact plane_ext h3 h4

theorem exp_argumentNear (θ : ℝ) {w : Plane} (hw : w ≠ 0) :
    Complex.exp (argumentNear θ w * Complex.I) = dirC w := by
  rw [argumentNear, Complex.ofReal_add, add_mul, Complex.exp_add,
    exp_angle (unitVector_ne θ) hw, dirC_unitVector, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

theorem abs_argumentNear {θ : ℝ} {w : Plane} (h : 0 < inner ℝ (unitVector θ) w) :
    |argumentNear θ w - θ| < π / 2 := by
  rw [argumentNear, add_sub_cancel_left, signedAngle, Complex.abs_arg_lt_pi_div_two_iff]
  left
  rw [inner_plane] at h; exact h

/-- The complex number whose argument is the signed angle. -/
def quot (a b : Plane) : ℂ := ⟨a 0 * b 0 + a 1 * b 1, a 0 * b 1 - a 1 * b 0⟩

theorem continuous_quot : Continuous fun p : Plane × Plane => quot p.1 p.2 := by
  have : (fun p : Plane × Plane => quot p.1 p.2) = fun p =>
      ((p.1 0 * p.2 0 + p.1 1 * p.2 1 : ℝ) : ℂ) +
        ((p.1 0 * p.2 1 - p.1 1 * p.2 0 : ℝ) : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp [quot]
  rw [this]
  fun_prop

theorem continuousAt_signedAngle {Z : Type*} [TopologicalSpace Z] {f g : Z → Plane}
    (hf : Continuous f) (hg : Continuous g) {z : Z} (h : quot (f z) (g z) ∈ Complex.slitPlane) :
    ContinuousAt (fun z => signedAngle (f z) (g z)) z :=
  (Complex.continuousAt_arg h).comp (f := fun z => quot (f z) (g z))
    (continuous_quot.comp (hf.prodMk hg)).continuousAt

theorem quot_mem_of_segment {p a b : Plane} (h : p ∉ segment ℝ a b) :
    quot (a - p) (b - p) ∈ Complex.slitPlane ∧ a - p ≠ 0 ∧ b - p ≠ 0 := by
  have ha : a - p ≠ 0 := fun h0 => h (by rw [← sub_eq_zero.1 h0]; exact left_mem_segment ℝ _ _)
  have hb : b - p ≠ 0 := fun h0 => h (by rw [← sub_eq_zero.1 h0]; exact right_mem_segment ℝ _ _)
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun hπ => ?_, fun h0 => ?_⟩, ha, hb⟩
  · obtain ⟨s, h0, h1, hp⟩ := opposite_of_angle hπ
    exact h ⟨s, 1 - s, h0.le, by linarith, by ring, hp.symm⟩
  · have h1 := exp_angle ha hb
    have hq : quot (a - p) (b - p) = (starRingEnd ℂ) (toC (a - p)) * toC (b - p) := by
      apply Complex.ext <;> simp [toC, quot] <;> ring
    rw [hq] at h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact toC_ne ha (by simpa using h0)
    · exact toC_ne hb h0

theorem abs_signedAngle_lt {p a b : Plane} (h : p ∉ segment ℝ a b) :
    |signedAngle (a - p) (b - p)| < π := by
  have h1 := (Complex.mem_slitPlane_iff_arg.1 (quot_mem_of_segment h).1).1
  have h2 := angle_mem (a - p) (b - p)
  exact abs_lt.2 ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩

/-! ### Integer valued functions -/

theorem const_of_int {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsPreconnected s)
    {f : Z → ℝ} (hf : ContinuousOn f s) (hz : ∀ x ∈ s, ∃ z : ℤ, f x = z) {x y : Z} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y := by
  have key : ∀ x ∈ s, ∀ y ∈ s, ¬ f x < f y := by
    intro x hx y hy hlt
    obtain ⟨a, ha⟩ := hz x hx
    obtain ⟨b, hb⟩ := hz y hy
    have hab : a + 1 ≤ b := by rw [ha, hb] at hlt; exact_mod_cast hlt
    have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    obtain ⟨z, hzs, hfz⟩ := hs.intermediate_value hx hy hf
      (show (a : ℝ) + 1 / 2 ∈ Icc (f x) (f y) by rw [ha, hb]; constructor <;> linarith)
    obtain ⟨c, hc⟩ := hz z hzs
    rw [hc] at hfz
    have : ((2 * c : ℤ) : ℝ) = ((2 * a + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

theorem encard_le_of_int {s : Set ℝ} {a : ℝ} {n : ℕ} (hz : ∀ x ∈ s, ∃ z : ℤ, x = z)
    (h : ∀ x ∈ s, a < x ∧ x < a + n) : s.encard ≤ n := by
  have hsub : s ⊆ (fun z : ℤ => (z : ℝ)) '' (Finset.Icc (⌊a⌋ + 1) (⌈a⌉ + n - 1) : Finset ℤ) := by
    intro x hx
    obtain ⟨z, rfl⟩ := hz x hx
    obtain ⟨h1, h2⟩ := h _ hx
    refine ⟨z, ?_, rfl⟩
    rw [Finset.coe_Icc, Set.mem_Icc]
    have k1 : ⌊a⌋ < z := Int.floor_lt.2 h1
    have k2 : (z : ℝ) < ((⌈a⌉ + n : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil a]
    have k2 : z < ⌈a⌉ + n := by exact_mod_cast k2
    omega
  refine (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]
  have := Int.ceil_le_floor_add_one a
  exact_mod_cast (by omega : (⌈a⌉ + (n : ℤ) - 1 + 1 - (⌊a⌋ + 1)).toNat ≤ n)

/-! ### Drawn vertices and edges -/

variable {P : MarkedConvexPolygon} {T : TriangulatedDisk P}

theorem drawing_injOn {x : Fin T.n → Plane} (hx : x ∈ drawingSpace T) :
    InjOn (plMap (vertexPosition T x)) (underlyingSpace T.complex) := by
  obtain ⟨-, h, hh⟩ := hx
  intro s hs t ht hst
  have : h ⟨s, hs⟩ = h ⟨t, ht⟩ := Subtype.ext (by rw [hh, hh]; exact hst)
  exact congrArg Subtype.val (h.injective this)

theorem plMap_vx {V : Type} [Fintype V] [DecidableEq V] (f : V → Plane) (v : V) :
    plMap f (vx v) = f v := by
  rw [plMap, Finset.sum_eq_single v (fun w _ hw => by rw [vx_ne hw, zero_smul]) (by simp), vx_self,
    one_smul]

theorem vertex_not_mem_segment {x : Fin T.n → Plane} (hx : x ∈ drawingSpace T)
    {a b v : Fin P.m ⊕ Fin T.n} (hab : {a, b} ∈ T.complex.faces) (hva : v ≠ a) (hvb : v ≠ b) :
    vertexPosition T x v ∉ segment ℝ (vertexPosition T x a) (vertexPosition T x b) := by
  rintro ⟨s, t, hs, ht, hst, he⟩
  have h1 : s • vx a + t • vx b ∈ underlyingSpace T.complex :=
    cell_subset hab (convex_cell _ (vx_mem (by simp)) (vx_mem (by simp)) hs ht hst)
  have h2 : vx v ∈ underlyingSpace T.complex :=
    cell_subset (T.complex.singleton_mem v) (vx_mem (by simp))
  have h3 : plMap (vertexPosition T x) (s • vx a + t • vx b) =
      plMap (vertexPosition T x) (vx v) := by
    rw [plMap_vx, ← he, ← plMap_vx (vertexPosition T x) a, ← plMap_vx (vertexPosition T x) b]
    simp only [plMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  have h4 := congrFun (drawing_injOn hx h1 h2 h3) v
  rw [vx_self, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, vx_ne hva, vx_ne hvb] at h4
  simp at h4

theorem vertexPosition_injective {x : Fin T.n → Plane} (hx : x ∈ drawingSpace T) :
    Function.Injective (vertexPosition T x) := by
  intro a b hab
  have h := drawing_injOn hx
    (cell_subset (T.complex.singleton_mem a) (vx_mem (Finset.mem_singleton_self a)))
    (cell_subset (T.complex.singleton_mem b) (vx_mem (Finset.mem_singleton_self b)))
    (by rw [plMap_vx, plMap_vx, hab])
  by_contra hne
  have := congrFun h a
  rw [vx_self, vx_ne hne] at this
  exact one_ne_zero this

/-! ### Short guide paths -/

theorem exists_ascending {x : Fin T.n → Plane} (hx : x ∈ drawingSpace T) {w : Plane} (hw : w ≠ 0) :
    ∀ (m : ℕ) (u : Fin T.n),
      (Finset.univ.filter fun i => inner ℝ w (x u) < inner ℝ w (x i)).card ≤ m →
      ∃ (M : ℕ) (g : ℕ → Fin P.m ⊕ Fin T.n), 1 ≤ M ∧ M ≤ m + 1 ∧ (∃ b, g 0 = Sum.inl b) ∧
        g M = Sum.inr u ∧ (∀ q < M, T.graph.Adj (g q) (g (q + 1))) ∧
        ∀ q < M, ∀ i, g q = Sum.inr i → inner ℝ w (x u) < inner ℝ w (x i) := by
  intro m
  induction m with
  | zero =>
    intro u hu
    obtain ⟨v, hv, hpos⟩ := exists_neighbour hx u hw
    rcases v with b | i
    · refine ⟨1, fun q => if q = 0 then Sum.inl b else Sum.inr u, le_rfl, le_rfl, ⟨b, rfl⟩, rfl,
        fun q hq => ?_, fun q hq i hi => ?_⟩
      · obtain rfl : q = 0 := by omega
        exact hv.symm
      · obtain rfl : q = 0 := by omega
        simp at hi
    · exfalso
      rw [Nat.le_zero, Finset.card_eq_zero] at hu
      have : i ∈ (Finset.univ.filter fun i => inner ℝ w (x u) < inner ℝ w (x i)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : vertexPosition T x (Sum.inr i) = x i := rfl
        rw [this, inner_sub_right] at hpos; linarith
      rw [hu] at this; simp at this
  | succ m ih =>
    intro u hu
    obtain ⟨v, hv, hpos⟩ := exists_neighbour hx u hw
    rcases v with b | i
    · refine ⟨1, fun q => if q = 0 then Sum.inl b else Sum.inr u, le_rfl, by omega, ⟨b, rfl⟩, rfl,
        fun q hq => ?_, fun q hq i hi => ?_⟩
      · obtain rfl : q = 0 := by omega
        exact hv.symm
      · obtain rfl : q = 0 := by omega
        simp at hi
    · have hlt : inner ℝ w (x u) < inner ℝ w (x i) := by
        have : vertexPosition T x (Sum.inr i) = x i := rfl
        rw [this, inner_sub_right] at hpos; linarith
      have hc : (Finset.univ.filter fun l => inner ℝ w (x i) < inner ℝ w (x l)).card <
          (Finset.univ.filter fun l => inner ℝ w (x u) < inner ℝ w (x l)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun l hl => ?_) |>.2 ⟨i, ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; linarith
        · simpa using hlt
        · simp
      obtain ⟨M, g, h1, h2, ⟨b, hb⟩, h3, h4, h5⟩ := ih i (by omega)
      refine ⟨M + 1, fun q => if q ≤ M then g q else Sum.inr u, by omega, by omega,
        ⟨b, by simpa using hb⟩, by simp, fun q hq => ?_, fun q hq l hl => ?_⟩
      · rcases Nat.lt_or_ge q M with h | h
        · simpa [h.le, Nat.succ_le_of_lt h] using h4 q h
        · obtain rfl : q = M := by omega
          simpa [h3] using hv.symm
      · have hqM : q ≤ M := by omega
        simp only [hqM, ite_true] at hl
        rcases Nat.lt_or_ge q M with h | h
        · exact hlt.trans (h5 q h l hl)
        · obtain rfl : q = M := by omega
          rw [h3] at hl
          rw [← Sum.inr_injective hl]; exact hlt

variable {k : ℕ} {i j : Fin k}

theorem exists_guide (A : AdmissiblePair P k) (hij : i ≠ j) :
    ∃ γ : GuidePath A i j, γ.M + 1 ≤ A.T.n := by
  classical
  have hn : 0 < A.T.n := Fin.pos (A.v i)
  obtain ⟨x, hx⟩ := drawingSpace_nonempty A.noDividingEdge hn
  have hv : A.v i ≠ A.v j := fun h => hij (A.v_injective h)
  have hw : x (A.v i) - x (A.v j) ≠ 0 := fun h => hv (Sum.inr_injective
    (vertexPosition_injective hx (a₁ := Sum.inr (A.v i)) (a₂ := Sum.inr (A.v j))
      (sub_eq_zero.1 h)))
  set w := x (A.v i) - x (A.v j) with hwdef
  have hlt : inner ℝ w (x (A.v j)) < inner ℝ w (x (A.v i)) := by
    have : 0 < (inner ℝ w w : ℝ) := real_inner_self_pos.2 hw
    have h2 : (inner ℝ w w : ℝ) = inner ℝ w (x (A.v i)) - inner ℝ w (x (A.v j)) := by
      conv_lhs => rw [show (inner ℝ w w : ℝ) = inner ℝ w (x (A.v i) - x (A.v j)) from rfl]
      exact inner_sub_right _ _ _
    linarith
  have hcard : (Finset.univ.filter fun l => inner ℝ w (x (A.v i)) < inner ℝ w (x l)).card + 2 ≤
      A.T.n := by
    have hsub : (Finset.univ.filter fun l => inner ℝ w (x (A.v i)) < inner ℝ w (x l)) ⊆
        (Finset.univ.erase (A.v i)).erase (A.v j) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro rfl; linarith
      · rintro rfl; exact lt_irrefl _ hl
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp [hv.symm]), Finset.card_erase_of_mem (by simp)] at h1
    have h2 : 1 < (Finset.univ : Finset (Fin A.T.n)).card :=
      Finset.one_lt_card.2 ⟨A.v i, by simp, A.v j, by simp, hv⟩
    rw [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  obtain ⟨M, g, h1, h2, ⟨b, hb⟩, h3, h4, h5⟩ := exists_ascending hx hw _ (A.v i) le_rfl
  refine ⟨{ M := M, one_le := h1, g := fun q => g q, step_ne := fun q => (h4 q q.2).1,
            step_edge := fun q => (h4 q q.2).2, start := b, g_zero := hb, g_last := h3,
            avoids := fun q hq => ?_ }, by simp only; omega⟩
  rcases Nat.lt_or_ge q.val M with h | h
  · have := h5 q h _ hq; linarith
  · have hqM : q.val = M := by have := q.2; omega
    rw [hqM, h3] at hq
    exact hv (Sum.inr_injective hq)

theorem exists_sideNormals (P : MarkedConvexPolygon) :
    ∃ β : Fin P.m → ℝ, ∀ b, IsSideNormalAt P b (β b) := by
  have : ∀ b : Fin P.m, ∃ θ : ℝ, IsSideNormalAt P b θ := by
    intro b
    obtain ⟨θ, c, hc, h⟩ := exists_unitVector (sideNormal_ne (P := P) b)
    refine ⟨θ, ?_, P.p b, ?_, P.p (P.next b), ?_, P.p_ne (P.next_ne b).symm⟩
    · rw [h]; exact maxFace_smul hc.le (mem_sideNormal b)
    · rw [h]; exact maxFace_smul hc.le (mem_sideNormal b)
    · rw [h]; exact maxFace_smul hc.le (mem_sideNormal_next b)
  exact ⟨fun b => (this b).choose, fun b => (this b).choose_spec⟩

theorem sideNormal_pos {b : Fin P.m} {θ : ℝ} (h : IsSideNormalAt P b θ) {o : Plane}
    (ho : o ∈ interior P.carrier) : 0 < inner ℝ (unitVector θ) (P.p b - o) := by
  have := aff_pos_of_interior (w := -unitVector θ) (c := -inner ℝ (unitVector θ) (P.p b))
    (neg_ne_zero.2 (unitVector_ne θ)) (A := P.carrier) (fun x hx => by
      have := h.1.2 x hx
      simp only [aff, inner_neg_left]; linarith) ho
  simp only [aff, inner_neg_left] at this
  rw [inner_sub_right]; linarith

/-! ### The winding function -/

section

variable {A : AdmissiblePair P k}

theorem guide_not_mem (hγ : GuidePath A i j) (x : ↥(drawingSpace A.T)) (q : Fin hγ.M) :
    x.val (A.v j) ∉ segment ℝ (vertexPosition A.T x.val (hγ.g q.castSucc))
      (vertexPosition A.T x.val (hγ.g q.succ)) :=
  vertex_not_mem_segment x.2 (v := Sum.inr (A.v j)) (hγ.step_edge q) (hγ.avoids _).symm
    (hγ.avoids _).symm

theorem continuous_vertexPosition (v : Fin P.m ⊕ Fin A.T.n) :
    Continuous fun x : ↥(drawingSpace A.T) => vertexPosition A.T x.val v := by
  rcases v with q | l
  · exact continuous_const
  · exact (continuous_apply l).comp continuous_subtype_val

/-- The total turn and the argument at the start. -/
def lift (γ : GuidePath A i j) (β : Fin P.m → ℝ) (x : ↥(drawingSpace A.T)) : ℝ :=
  totalTurn γ x + argumentNear (β γ.start) (P.p γ.start - x.val (A.v j))

theorem continuous_lift (γ : GuidePath A i j) {β : Fin P.m → ℝ}
    (hβ : ∀ b, IsSideNormalAt P b (β b)) :
    Continuous (lift γ β) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine ContinuousAt.add ?_ (continuousAt_const.add ?_)
  · unfold totalTurn
    refine tendsto_finsetSum _ fun q _ => ?_
    exact continuousAt_signedAngle
      ((continuous_vertexPosition _).sub (continuous_vertexPosition (Sum.inr (A.v j))))
      ((continuous_vertexPosition _).sub (continuous_vertexPosition (Sum.inr (A.v j))))
      (quot_mem_of_segment (guide_not_mem γ x q)).1
  · refine continuousAt_signedAngle continuous_const
      (continuous_const.sub (continuous_vertexPosition (Sum.inr (A.v j)))) (Or.inl ?_)
    have := sideNormal_pos (hβ γ.start) (x.2.1 (A.v j))
    rw [inner_plane] at this; exact this

theorem exp_lift (γ : GuidePath A i j) (β : Fin P.m → ℝ) (x : ↥(drawingSpace A.T)) :
    Complex.exp (lift γ β x * Complex.I) = dirC (x.val (A.v i) - x.val (A.v j)) := by
  have hne : ∀ q, vertexPosition A.T x.val (γ.g q) - x.val (A.v j) ≠ 0 := fun q h =>
    γ.avoids q (vertexPosition_injective x.2 (a₂ := Sum.inr (A.v j)) (sub_eq_zero.1 h))
  have hprod : ∀ (M : ℕ) (g : Fin (M + 1) → Plane), (∀ q, g q ≠ 0) →
      Complex.exp ((∑ q : Fin M, signedAngle (g q.castSucc) (g q.succ) : ℝ) * Complex.I) =
        dirC (g (Fin.last M)) / dirC (g 0) := by
    intro M
    induction M with
    | zero => intro g hg; simp [div_self (dirC_ne (hg 0))]
    | succ M ih =>
      intro g hg
      rw [Fin.sum_univ_castSucc, Complex.ofReal_add, add_mul, Complex.exp_add,
        exp_angle (hg _) (hg _)]
      have := ih (fun q => g q.castSucc) fun q => hg _
      simp only [Fin.succ_castSucc] at this ⊢
      rw [this, Fin.succ_last, Fin.castSucc_zero]
      field_simp [dirC_ne (hg 0), dirC_ne (hg (Fin.last M).castSucc)]
  have h0 : vertexPosition A.T x.val (γ.g 0) = P.p γ.start := by rw [γ.g_zero]; rfl
  have h1 : vertexPosition A.T x.val (γ.g (Fin.last γ.M)) = x.val (A.v i) := by rw [γ.g_last]; rfl
  have hs := hne 0
  rw [h0] at hs
  rw [lift, Complex.ofReal_add, add_mul, Complex.exp_add, exp_argumentNear _ hs, totalTurn,
    hprod γ.M (fun q => vertexPosition A.T x.val (γ.g q) - x.val (A.v j)) hne]
  rw [h0, h1, div_mul_cancel₀ _ (dirC_ne hs)]

theorem int_of_exp_eq {a b : ℝ} (h : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I)) :
    ∃ z : ℤ, (a - b) / (2 * π) = z := by
  obtain ⟨n, hn⟩ := exists_int_of_exp (x := a - b) (by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)])
  exact ⟨n, by rw [hn]; field_simp⟩

theorem winding_eq (γ : GuidePath A i j) (α₀ : ℝ) (β : Fin P.m → ℝ) (x : ↥(drawingSpace A.T)) :
    windingFunction γ α₀ β x =
      (lift γ β x - argumentNear α₀ (x.val (A.v i) - x.val (A.v j))) / (2 * π) := by
  rw [windingFunction, lift]; ring

theorem winding_continuousOn (γ : GuidePath A i j) {α₀ : ℝ} {β : Fin P.m → ℝ}
    (hβ : ∀ b, IsSideNormalAt P b (β b)) :
    ContinuousOn (windingFunction γ α₀ β) (directedDrawings A i j (unitVector α₀)) := by
  have : windingFunction γ α₀ β = _ := funext (winding_eq γ α₀ β)
  rw [this]
  intro x hx
  refine ContinuousAt.continuousWithinAt ((((continuous_lift γ hβ).continuousAt).sub
    (continuousAt_const.add ?_)).div_const _)
  refine continuousAt_signedAngle continuous_const
    ((continuous_vertexPosition (Sum.inr (A.v i))).sub (continuous_vertexPosition
      (Sum.inr (A.v j)))) (Or.inl ?_)
  have hx : 0 < inner ℝ (unitVector α₀) (x.val (A.v i) - x.val (A.v j)) := hx
  rw [inner_plane] at hx; exact hx

theorem winding_int (hij : i ≠ j) (γ : GuidePath A i j) (α₀ : ℝ) (β : Fin P.m → ℝ)
    (x : ↥(drawingSpace A.T)) : ∃ z : ℤ, windingFunction γ α₀ β x = z := by
  have hne : x.val (A.v i) - x.val (A.v j) ≠ 0 := fun h => hij (A.v_injective (Sum.inr_injective
    (vertexPosition_injective x.2 (a₁ := Sum.inr (A.v i)) (a₂ := Sum.inr (A.v j))
      (sub_eq_zero.1 h))))
  rw [winding_eq]
  exact int_of_exp_eq (by rw [exp_lift, exp_argumentNear _ hne])

theorem winding_sub (γ γ' : GuidePath A i j) (α₀ : ℝ) {β : Fin P.m → ℝ}
    (hβ : ∀ b, IsSideNormalAt P b (β b)) : ∃ d : ℝ, ∀ x,
      windingFunction γ α₀ β x - windingFunction γ' α₀ β x = d := by
  have hn : 0 < A.T.n := Fin.pos (A.v i)
  obtain ⟨x₀, hx₀⟩ := drawingSpace_nonempty A.noDividingEdge hn
  obtain ⟨K, hK, K0, K1, -⟩ := exists_paths A.noDividingEdge hn
  have hconn : IsPreconnected (univ : Set ↥(drawingSpace A.T)) := by
    refine isPreconnected_of_forall ⟨x₀, hx₀⟩ fun y _ => ⟨range fun t => K (⟨x₀, hx₀⟩, y, t),
      subset_univ _, ⟨0, K0 _ _⟩, ⟨1, K1 _ _⟩, ?_⟩
    exact isPreconnected_range (hK.comp (by fun_prop))
  have he : ∀ x, windingFunction γ α₀ β x - windingFunction γ' α₀ β x =
      (lift γ β x - lift γ' β x) / (2 * π) := fun x => by
    rw [winding_eq, winding_eq]; ring
  let x₁ : ↥(drawingSpace A.T) := ⟨x₀, hx₀⟩
  refine ⟨(lift γ β x₁ - lift γ' β x₁) / (2 * π), fun x => ?_⟩
  rw [he]
  exact const_of_int hconn (f := fun x => (lift γ β x - lift γ' β x) / (2 * π))
    (((continuous_lift γ hβ).sub (continuous_lift γ' hβ)).div_const _).continuousOn
    (fun x _ => int_of_exp_eq (by rw [exp_lift, exp_lift])) (mem_univ x) (mem_univ x₁)

theorem winding_encard (hij : i ≠ j) (γ : GuidePath A i j) (α₀ : ℝ) {β : Fin P.m → ℝ}
    (hβ : ∀ b, IsSideNormalAt P b (β b)) :
    (windingFunction γ α₀ β '' directedDrawings A i j (unitVector α₀)).encard ≤ A.T.n := by
  obtain ⟨γ₀, h₀⟩ := exists_guide A hij
  obtain ⟨d, hd⟩ := winding_sub γ γ₀ α₀ hβ
  have hπ := Real.pi_pos
  have him : windingFunction γ α₀ β '' directedDrawings A i j (unitVector α₀) =
      (fun t => t + d) '' (windingFunction γ₀ α₀ β '' directedDrawings A i j (unitVector α₀)) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    have := hd x; linarith
  rw [him]
  refine (Set.encard_image_le _ _).trans (le_trans (encard_le_of_int (n := γ₀.M + 1)
    (a := (β γ₀.start - α₀) / (2 * π) - (γ₀.M + 1) / 2) ?_ ?_) (by exact_mod_cast h₀))
  · rintro _ ⟨x, -, rfl⟩; exact winding_int hij γ₀ α₀ β x
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := abs_lt.1 (abs_argumentNear (θ := α₀) hx)
    have h2 := abs_lt.1 (abs_argumentNear (sideNormal_pos (hβ γ₀.start) (x.2.1 (A.v j))))
    have h3 : |totalTurn γ₀ x| ≤ γ₀.M * π := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ _q : Fin γ₀.M, π = γ₀.M * π := by simp
      rw [← this]
      exact Finset.sum_le_sum fun q _ => (abs_signedAngle_lt (guide_not_mem γ₀ x q)).le
    have h3 := abs_le.1 h3
    have e : windingFunction γ₀ α₀ β x * (2 * π) = totalTurn γ₀ x -
        argumentNear α₀ (x.val (A.v i) - x.val (A.v j)) +
        argumentNear (β γ₀.start) (P.p γ₀.start - x.val (A.v j)) := by
      rw [windingFunction]; field_simp
    have e2 : (β γ₀.start - α₀) / (2 * π) * (2 * π) = β γ₀.start - α₀ := by field_simp
    push_cast
    constructor
    · refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℝ) ≤ 2 * π)
      rw [e, sub_mul, e2]; nlinarith
    · refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℝ) ≤ 2 * π)
      rw [e, add_mul, sub_mul, e2]; nlinarith

end

end LinearConstraintsConnectedFibresAllDrawings
