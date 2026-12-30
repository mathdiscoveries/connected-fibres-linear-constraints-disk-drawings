/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Defs
public import Mathlib.Analysis.Convex.Topology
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
# Facts about marked convex polygons

The cyclic order of the boundary points, supporting lines of the sides, the sign changes of affine
functions around the boundary, and intersections of sides.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set

/-! ### The plane -/

theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

theorem inner_plane (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The affine function `x ↦ ⟨w, x⟩ - c`. -/
def aff (w : Plane) (c : ℝ) (x : Plane) : ℝ := inner ℝ w x - c

theorem aff_eq (w : Plane) (c : ℝ) (x : Plane) : aff w c x = w 0 * x 0 + w 1 * x 1 - c := by
  rw [aff, inner_plane]

theorem aff_sum {ι : Type*} (s : Finset ι) (t : ι → ℝ) (f : ι → Plane) (h : ∑ i ∈ s, t i = 1)
    (w : Plane) (c : ℝ) : aff w c (∑ i ∈ s, t i • f i) = ∑ i ∈ s, t i * aff w c (f i) := by
  simp only [aff, inner_sum, inner_smul_right, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h,
    one_mul]

theorem aff_combo (w : Plane) (c : ℝ) (x y : Plane) (a b : ℝ) (h : a + b = 1) :
    aff w c (a • x + b • y) = a * aff w c x + b * aff w c y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [aff_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem convex_aff_nonneg (w : Plane) (c : ℝ) : Convex ℝ {x | 0 ≤ aff w c x} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ aff w c _
  rw [aff_combo _ _ _ _ _ _ hab]
  have hx : 0 ≤ aff w c x := hx
  have hy : 0 ≤ aff w c y := hy
  positivity

theorem convex_aff_pos (w : Plane) (c : ℝ) : Convex ℝ {x | 0 < aff w c x} := by
  intro x hx y hy a b ha hb hab
  change 0 < aff w c _
  rw [aff_combo _ _ _ _ _ _ hab]
  have hx : 0 < aff w c x := hx
  have hy : 0 < aff w c y := hy
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa
  · nlinarith [mul_pos ha hx, mul_nonneg hb hy.le]

theorem continuous_aff (w : Plane) (c : ℝ) : Continuous (aff w c) := by
  unfold aff; fun_prop

/-- The normal vector of the affine function `signedArea a b`. -/
def areaNormal (a b : Plane) : Plane := !₂[-(b 1 - a 1), b 0 - a 0]

theorem signedArea_eq_aff (a b x : Plane) :
    signedArea a b x = aff (areaNormal a b) (inner ℝ (areaNormal a b) a) x := by
  simp only [aff, inner_plane, signedArea, areaNormal]; simp; ring

theorem areaNormal_ne {a b : Plane} (h : a ≠ b) : areaNormal a b ≠ 0 := by
  intro h0
  apply h
  have e0 : (areaNormal a b) 0 = 0 := by rw [h0]; rfl
  have e1 : (areaNormal a b) 1 = 0 := by rw [h0]; rfl
  simp only [areaNormal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  exact plane_ext (by linarith) (by linarith)

theorem signedArea_rot (a b c : Plane) : signedArea a b c = signedArea b c a := by
  simp only [signedArea]; ring

theorem signedArea_swap (a b c : Plane) : signedArea b a c = -signedArea a b c := by
  simp only [signedArea]; ring

theorem signedArea_swap' (a b c : Plane) : signedArea a c b = -signedArea a b c := by
  simp only [signedArea]; ring

@[simp] theorem signedArea_self_left (a b : Plane) : signedArea a b a = 0 := by
  simp only [signedArea]; ring

@[simp] theorem signedArea_self_right (a b : Plane) : signedArea a b b = 0 := by
  simp only [signedArea]; ring

/-- Four points and an affine function. -/
theorem area_four (w : Plane) (c : ℝ) (q r s t : Plane) :
    signedArea r s t * aff w c q + signedArea q r t * aff w c s =
      signedArea q s t * aff w c r + signedArea q r s * aff w c t := by
  simp only [signedArea, aff_eq]; ring

theorem area_four_sum (q r s t : Plane) :
    signedArea r s t + signedArea q r t = signedArea q s t + signedArea q r s := by
  simp only [signedArea]; ring

theorem signedArea_combo_right (X Y e : Plane) {a b : ℝ} (hab : a + b = 1) :
    signedArea X (a • X + b • Y) e = b * signedArea X Y e := by
  obtain rfl : a = 1 - b := by linarith
  simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem signedArea_combo_left (X Y e : Plane) {a b : ℝ} (hab : a + b = 1) :
    signedArea (a • X + b • Y) Y e = a * signedArea X Y e := by
  obtain rfl : a = 1 - b := by linarith
  simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Barycentric coordinates in a triangle. -/
theorem signedArea_smul (a b c y : Plane) :
    signedArea a b c • y = signedArea y b c • a + signedArea a y c • b + signedArea a b y • c := by
  apply plane_ext <;>
    simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem signedArea_split (a b c y : Plane) :
    signedArea a b c = signedArea y b c + signedArea a y c + signedArea a b y := by
  simp only [signedArea]; ring

/-- An affine function that vanishes at three points off one line vanishes everywhere. -/
theorem aff_eq_zero_of_three {w : Plane} {c : ℝ} {a b d : Plane} (h : signedArea a b d ≠ 0)
    (ha : aff w c a = 0) (hb : aff w c b = 0) (hd : aff w c d = 0) : w = 0 ∧ c = 0 := by
  rw [aff_eq] at ha hb hd
  have h0 : signedArea a b d * w 0 = 0 := by
    simp only [signedArea]
    linear_combination (d 1 - a 1) * (hb - ha) - (b 1 - a 1) * (hd - ha)
  have h1 : signedArea a b d * w 1 = 0 := by
    simp only [signedArea]
    linear_combination (b 0 - a 0) * (hd - ha) - (d 0 - a 0) * (hb - ha)
  have w0 := (mul_eq_zero.1 h0).resolve_left h
  have w1 := (mul_eq_zero.1 h1).resolve_left h
  refine ⟨plane_ext w0 w1, ?_⟩
  rw [w0, w1] at ha
  linarith

/-- A nonconstant affine function that is nonnegative on a set is positive on its interior. -/
theorem aff_pos_of_interior {w : Plane} {c : ℝ} (hw : w ≠ 0) {A : Set Plane}
    (h : ∀ x ∈ A, 0 ≤ aff w c x) {x : Plane} (hx : x ∈ interior A) : 0 < aff w c x := by
  have hc : Continuous fun ε : ℝ => x - ε • w := by fun_prop
  have hev := (hc.tendsto 0).eventually (show ∀ᶠ y in nhds (x - (0 : ℝ) • w), y ∈ interior A by
    rw [zero_smul, sub_zero]; exact isOpen_interior.mem_nhds hx)
  obtain ⟨ε, h1, h2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have h3 := h _ (interior_subset h1)
  have h4 : aff w c (x - ε • w) = aff w c x - ε * ‖w‖ ^ 2 := by
    simp only [aff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have h5 : 0 < ε * ‖w‖ ^ 2 := mul_pos h2 (by positivity)
  linarith

theorem signedArea_pos_of_interior {a b : Plane} (hab : a ≠ b) {A : Set Plane}
    (h : ∀ x ∈ A, 0 ≤ signedArea a b x) {x : Plane} (hx : x ∈ interior A) :
    0 < signedArea a b x := by
  rw [signedArea_eq_aff]
  exact aff_pos_of_interior (areaNormal_ne hab) (fun y hy => by
    rw [← signedArea_eq_aff]; exact h y hy) hx

/-- A triangle with nonzero area in a convex set has interior points of the set: those with
positive barycentric coordinates. -/
theorem mem_interior_of_triangle {A : Set Plane} (hA : Convex ℝ A) {a b c y : Plane} (ha : a ∈ A)
    (hb : b ∈ A) (hc : c ∈ A) (h : 0 < signedArea a b c) (h1 : 0 < signedArea y b c)
    (h2 : 0 < signedArea a y c) (h3 : 0 < signedArea a b y) : y ∈ interior A := by
  have hcont : ∀ a b : Plane, Continuous (signedArea a b) := fun a b => by
    have : signedArea a b = aff (areaNormal a b) (inner ℝ (areaNormal a b) a) :=
      funext fun x => signedArea_eq_aff a b x
    rw [this]; exact continuous_aff _ _
  let U : Set Plane := {y | 0 < signedArea b c y} ∩ ({y | 0 < signedArea c a y} ∩
    {y | 0 < signedArea a b y})
  have hU : IsOpen U := (isOpen_lt continuous_const (hcont b c)).inter
    ((isOpen_lt continuous_const (hcont c a)).inter (isOpen_lt continuous_const (hcont a b)))
  refine interior_maximal ?_ hU ⟨by change 0 < signedArea b c y; rw [← signedArea_rot]; exact h1,
    by change 0 < signedArea c a y; rw [signedArea_rot]; exact h2, h3⟩
  rintro z ⟨z1, z2, z3⟩
  have z1 : 0 < signedArea z b c := by rw [signedArea_rot]; exact z1
  have z2 : 0 < signedArea a z c := by rw [← signedArea_rot]; exact z2
  have z3 : 0 < signedArea a b z := z3
  have hz : z = (signedArea z b c / signedArea a b c) • a +
      (signedArea a z c / signedArea a b c) • b + (signedArea a b z / signedArea a b c) • c := by
    have h' := congrArg (fun x => (signedArea a b c)⁻¹ • x) (signedArea_smul a b c z)
    simpa only [inv_smul_smul₀ h.ne', smul_add, smul_smul, ← div_eq_inv_mul] using h'
  rw [hz]
  have hs : signedArea z b c / signedArea a b c + signedArea a z c / signedArea a b c +
      signedArea a b z / signedArea a b c = 1 := by
    rw [← add_div, ← add_div, ← signedArea_split, div_self h.ne']
  have := hA.sum_mem (t := Finset.univ) (w := ![signedArea z b c / signedArea a b c,
    signedArea a z c / signedArea a b c, signedArea a b z / signedArea a b c]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simpa [Fin.sum_univ_three] using hs)
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

namespace MarkedConvexPolygon

variable (P : MarkedConvexPolygon)

/-! ### The cyclic order -/

theorem next_val (q : Fin P.m) :
    (P.next q).val = if q.val + 1 = P.m then 0 else q.val + 1 := by
  have := q.2
  change (q.val + 1) % P.m = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem next_ne (q : Fin P.m) : P.next q ≠ q := by
  intro h
  have h := congrArg Fin.val h
  have := P.three_le
  rw [next_val] at h
  split_ifs at h <;> omega

theorem next_next_ne (q : Fin P.m) : P.next (P.next q) ≠ q := by
  intro h
  have h := congrArg Fin.val h
  have := P.three_le
  rw [next_val, next_val] at h
  split_ifs at h <;> omega

theorem next_injective : Function.Injective P.next := by
  intro q r h
  have h := congrArg Fin.val h
  have := q.2
  have := r.2
  rw [next_val, next_val] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem next_surjective : Function.Surjective P.next :=
  Finite.surjective_of_injective P.next_injective

/-- The index before `q`. -/
def prev (q : Fin P.m) : Fin P.m := (P.next_surjective q).choose

theorem next_prev (q : Fin P.m) : P.next (P.prev q) = q := (P.next_surjective q).choose_spec

theorem prev_next (q : Fin P.m) : P.prev (P.next q) = q := P.next_injective (P.next_prev _)

theorem p_mem (q : Fin P.m) : P.p q ∈ P.carrier := subset_convexHull ℝ _ ⟨q, rfl⟩

theorem convex : Convex ℝ P.carrier := convex_convexHull ℝ _

theorem isCompact : IsCompact P.carrier := (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

theorem p_ne {q r : Fin P.m} (h : q ≠ r) : P.p q ≠ P.p r := fun h' => h (P.p_injective h')

/-- `a, b, c` are in this cyclic order. -/
def Cyc (a b c : Fin P.m) : Prop := (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

theorem area_nonneg_of_cyc {a b c : Fin P.m} (h : P.Cyc a b c) :
    0 ≤ signedArea (P.p a) (P.p b) (P.p c) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact P.counterclockwise _ _ _ h1 h2
  · rw [signedArea_rot]; exact P.counterclockwise _ _ _ h1 h2
  · rw [← signedArea_rot]; exact P.counterclockwise _ _ _ h1 h2

theorem cyc_next {q r : Fin P.m} (h1 : r ≠ q) (h2 : r ≠ P.next q) : P.Cyc q (P.next q) r := by
  have h1 : r.val ≠ q.val := fun h => h1 (Fin.ext h)
  have h2 : r.val ≠ (P.next q).val := fun h => h2 (Fin.ext h)
  have := q.2
  have := r.2
  have := P.three_le
  simp only [Cyc, Fin.lt_def]
  rw [next_val] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- All of `P` lies weakly to the left of the line from a listed point to the next one. -/
theorem area_next_nonneg (q : Fin P.m) {x : Plane} (hx : x ∈ P.carrier) :
    0 ≤ signedArea (P.p q) (P.p (P.next q)) x := by
  rw [signedArea_eq_aff]
  refine convexHull_min ?_ (convex_aff_nonneg _ _) hx
  rintro _ ⟨r, rfl⟩
  change 0 ≤ aff _ _ _
  rw [← signedArea_eq_aff]
  by_cases h1 : r = q
  · rw [h1, signedArea_self_left]
  by_cases h2 : r = P.next q
  · rw [h2, signedArea_self_right]
  exact P.area_nonneg_of_cyc (P.cyc_next h1 h2)

theorem area_next_pos (q : Fin P.m) {x : Plane} (hx : x ∈ interior P.carrier) :
    0 < signedArea (P.p q) (P.p (P.next q)) x :=
  signedArea_pos_of_interior (P.p_ne (P.next_ne q).symm) (fun _ hy => P.area_next_nonneg q hy) hx

/-- Some listed point is off the line through two given ones. -/
theorem exists_off_line {q s : Fin P.m} (h : q ≠ s) :
    ∃ e, signedArea (P.p q) (P.p s) (P.p e) ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨i, j, l, hijl⟩ := P.not_collinear
  obtain ⟨h0, -⟩ := aff_eq_zero_of_three hijl
    (by rw [← signedArea_eq_aff]; exact hno i) (by rw [← signedArea_eq_aff]; exact hno j)
    (by rw [← signedArea_eq_aff]; exact hno l)
  exact areaNormal_ne (P.p_ne h) h0

theorem interior_nonempty : (interior P.carrier).Nonempty := by
  obtain ⟨i, j, l, h⟩ := P.not_collinear
  have key : ∀ a b c : Plane, a ∈ P.carrier → b ∈ P.carrier → c ∈ P.carrier →
      0 < signedArea a b c → (interior P.carrier).Nonempty := by
    intro a b c ha hb hc h
    refine ⟨(1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c,
      mem_interior_of_triangle P.convex ha hb hc h ?_ ?_ ?_⟩ <;>
    · have : 0 < signedArea a b c / 3 := by positivity
      convert this using 1
      simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rcases lt_or_gt_of_ne h with h | h
  · refine key _ _ _ (P.p_mem j) (P.p_mem i) (P.p_mem l) ?_
    rw [signedArea_swap]; linarith
  · exact key _ _ _ (P.p_mem i) (P.p_mem j) (P.p_mem l) h

/-- A corner of a triangle of listed points is between the other two: if `a, b, c` are collinear
and an off-line point comes after them in the cyclic order, then an affine function that is
positive at `a` and `c` is positive at `b`. -/
theorem between {a b c e : Fin P.m} (h1 : P.Cyc a b e) (h2 : P.Cyc b c e)
    (h0 : signedArea (P.p a) (P.p b) (P.p c) = 0)
    (he : signedArea (P.p a) (P.p c) (P.p e) ≠ 0) {w : Plane} {d : ℝ}
    (ha : 0 < aff w d (P.p a)) (hc : 0 < aff w d (P.p c)) : 0 < aff w d (P.p b) := by
  have e1 := P.area_nonneg_of_cyc h1
  have e2 := P.area_nonneg_of_cyc h2
  have i1 := area_four w d (P.p a) (P.p b) (P.p c) (P.p e)
  have i2 := area_four_sum (P.p a) (P.p b) (P.p c) (P.p e)
  rw [h0, zero_mul, add_zero] at i1
  rw [h0, add_zero] at i2
  set x := signedArea (P.p b) (P.p c) (P.p e)
  set y := signedArea (P.p a) (P.p b) (P.p e)
  rw [← i2] at i1 he
  have hxy : 0 < x + y := lt_of_le_of_ne (by positivity) (Ne.symm he)
  have : 0 < (x + y) * aff w d (P.p b) := by
    rw [← i1]
    rcases e2.eq_or_lt with h | h
    · rw [← h] at hxy ⊢
      have : 0 < y := by linarith
      nlinarith [mul_pos this hc]
    · nlinarith [mul_pos h ha, mul_nonneg e1 hc.le]
  exact (mul_pos_iff_of_pos_left hxy).1 this

/-- An affine function does not alternate four times around the boundary. -/
theorem no_alternation {q r s t : Fin P.m} (h1 : P.Cyc q r s) (h2 : P.Cyc q s t) {w : Plane} {d : ℝ}
    (hq : 0 < aff w d (P.p q)) (hr : aff w d (P.p r) ≤ 0) (hs : 0 < aff w d (P.p s))
    (ht : aff w d (P.p t) ≤ 0) : False := by
  have h3 : P.Cyc r s t := by simp only [Cyc, Fin.lt_def] at *; omega
  have h4 : P.Cyc q r t := by simp only [Cyc, Fin.lt_def] at *; omega
  have a1 := P.area_nonneg_of_cyc h1
  have a2 := P.area_nonneg_of_cyc h2
  have a3 := P.area_nonneg_of_cyc h3
  have a4 := P.area_nonneg_of_cyc h4
  have i1 := area_four w d (P.p q) (P.p r) (P.p s) (P.p t)
  have i2 := area_four_sum (P.p q) (P.p r) (P.p s) (P.p t)
  have r1 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 a2) hr
  have r2 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 a1) ht
  have p1 := mul_nonneg a3 hq.le
  have p2 := mul_nonneg a4 hs.le
  have z1 : signedArea (P.p r) (P.p s) (P.p t) = 0 := by
    have : signedArea (P.p r) (P.p s) (P.p t) * aff w d (P.p q) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hq.ne'
  have z2 : signedArea (P.p q) (P.p r) (P.p t) = 0 := by
    have : signedArea (P.p q) (P.p r) (P.p t) * aff w d (P.p s) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hs.ne'
  have z3 : signedArea (P.p q) (P.p r) (P.p s) = 0 := by linarith
  have z4 : signedArea (P.p q) (P.p s) (P.p t) = 0 := by linarith
  have hqs : q ≠ s := by rintro rfl; simp only [Cyc, Fin.lt_def] at h1; omega
  obtain ⟨e, he⟩ := P.exists_off_line hqs
  have heq : e ≠ q := by rintro rfl; simp at he
  have hes : e ≠ s := by rintro rfl; simp at he
  have her : e ≠ r := by
    rintro rfl; rw [signedArea_swap'] at he; exact he (by rw [z3, neg_zero])
  have het : e ≠ t := by rintro rfl; exact he z4
  by_cases hc : P.Cyc q s e
  · refine absurd (P.between (a := q) (b := r) (c := s) (e := e) ?_ ?_ z3 he hq hs) (not_lt.2 hr)
    all_goals
      simp only [Cyc, Fin.lt_def, ne_eq, Fin.ext_iff] at *; omega
  · refine absurd (P.between (a := s) (b := t) (c := q) (e := e) ?_ ?_
      (by rw [← signedArea_rot]; exact z4) (by rw [signedArea_swap]; exact neg_ne_zero.2 he) hs hq)
      (not_lt.2 ht)
    all_goals
      simp only [Cyc, Fin.lt_def, ne_eq, Fin.ext_iff] at *; omega

/-- If a nonconstant affine function vanishes at a listed point and at an interior point, it has
opposite signs at the two neighbours of the listed point. -/
theorem neighbours_opposite {q : Fin P.m} {w : Plane} {c : ℝ} (hw : w ≠ 0)
    (hq : aff w c (P.p (P.next q)) = 0) {o : Plane} (ho : o ∈ interior P.carrier)
    (h0 : aff w c o = 0) : aff w c (P.p q) * aff w c (P.p (P.next (P.next q))) < 0 := by
  have a1 := P.area_next_pos q ho
  have a2 := P.area_next_pos (P.next q) ho
  have i := area_four w c (P.p q) (P.p (P.next q)) (P.p (P.next (P.next q))) o
  rw [hq, h0, mul_zero, mul_zero, add_zero] at i
  have hne : aff w c (P.p q) ≠ 0 := fun h => by
    exact hw (aff_eq_zero_of_three a1.ne' h hq h0).1
  have h2 := mul_pos (mul_pos a2 a2) (mul_self_pos.2 hne)
  by_contra h
  push Not at h
  have h3 := mul_nonneg (mul_pos a2 a1).le h
  have h4 : signedArea (P.p (P.next q)) (P.p (P.next (P.next q))) o * aff w c (P.p q) *
    (signedArea (P.p (P.next q)) (P.p (P.next (P.next q))) o * aff w c (P.p q) +
      signedArea (P.p q) (P.p (P.next q)) o * aff w c (P.p (P.next (P.next q)))) = 0 := by
    rw [i, mul_zero]
  nlinarith

/-- The points of `P` are the convex combinations of the listed points. -/
theorem mem_carrier_iff {x : Plane} : x ∈ P.carrier ↔
    ∃ t : Fin P.m → ℝ, (∀ q, 0 ≤ t q) ∧ ∑ q, t q = 1 ∧ ∑ q, t q • P.p q = x := by
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ t : Fin P.m → ℝ, (∀ q, 0 ≤ t q) ∧ ∑ q, t q = 1 ∧
      ∑ q, t q • P.p q = x}) ?_ ?_ hx
    · rintro _ ⟨q, rfl⟩
      refine ⟨Pi.single q 1, fun r => ?_, by simp, ?_⟩
      · by_cases h : r = q
        · subst h; simp
        · simp [h]
      · rw [Finset.sum_eq_single q (fun r _ h => by simp [h]) (by simp)]; simp
    · rintro _ ⟨t, h0, h1, rfl⟩ _ ⟨s, k0, k1, rfl⟩ a b ha hb hab
      refine ⟨fun q => a * t q + b * s q, fun q => ?_, ?_, ?_⟩
      · have := h0 q; have := k0 q; positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, k1]; linarith
      · simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  · rintro ⟨t, h0, h1, rfl⟩
    exact P.convex.sum_mem (fun q _ => h0 q) h1 fun q _ => P.p_mem q

/-- A convex combination of the listed points with positive weights is an interior point. -/
theorem mem_interior_of_pos {t : Fin P.m → ℝ} (h0 : ∀ q, 0 < t q) (h1 : ∑ q, t q = 1) :
    ∑ q, t q • P.p q ∈ interior P.carrier := by
  obtain ⟨o, ho⟩ := P.interior_nonempty
  obtain ⟨s, s0, s1, rfl⟩ := P.mem_carrier_iff.1 (interior_subset ho)
  have hne : (Finset.univ : Finset (Fin P.m)).Nonempty :=
    ⟨⟨0, by have := P.three_le; omega⟩, Finset.mem_univ _⟩
  obtain ⟨q₀, -, hq₀⟩ := Finset.univ.exists_min_image t hne
  set ε := min (t q₀) (1 / 2)
  have hε : 0 < ε := lt_min (h0 q₀) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hs : ∀ q, s q ≤ 1 := fun q => s1 ▸ Finset.single_le_sum (fun r _ => s0 r) (Finset.mem_univ q)
  have hle : ∀ q, ε * s q ≤ t q := fun q => by
    have := (min_le_left (t q₀) (1 / 2)).trans (hq₀ q (Finset.mem_univ q))
    nlinarith [hs q, s0 q]
  have hy : ∑ q, ((t q - ε * s q) / (1 - ε)) • P.p q ∈ P.carrier := by
    refine P.mem_carrier_iff.2 ⟨_, fun q => div_nonneg (by linarith [hle q]) (by linarith), ?_, rfl⟩
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, s1, mul_one,
      div_self (by linarith)]
  have := P.convex.combo_interior_self_mem_interior ho hy hε (by linarith : 0 ≤ 1 - ε) (by ring)
  convert this using 1
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul, smul_smul, ← add_smul, mul_div_cancel₀ _ (by linarith : (1 - ε) ≠ 0)]
  congr 1; ring

/-- The segment between two consecutive listed points contains no other listed point. -/
theorem not_mem_side {r s : Fin P.m} (h1 : s ≠ r) (h2 : s ≠ P.next r) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : P.p s ≠ a • P.p r + b • P.p (P.next r) := by
  intro h
  have hCE : P.p r ≠ P.p (P.next r) := P.p_ne (P.next_ne r).symm
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha fun h0 => h2 (P.p_injective ?_)
    rw [h, ← h0, show b = 1 by linarith]; simp
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb fun h0 => h1 (P.p_injective ?_)
    rw [h, ← h0, show a = 1 by linarith]; simp
  have hz : signedArea (P.p r) (P.p (P.next r)) (P.p s) = 0 := by
    rw [h, signedArea_eq_aff, aff_combo _ _ _ _ _ _ hab, ← signedArea_eq_aff,
      ← signedArea_eq_aff]; simp
  obtain ⟨e, he⟩ := P.exists_off_line (P.next_ne r).symm
  have e1 : e ≠ r := by rintro rfl; simp at he
  have e2 : e ≠ P.next r := by rintro rfl; simp at he
  have e3 : e ≠ s := by rintro rfl; exact he hz
  have key : ∀ X Y : Plane, X ≠ Y → 0 < aff (Y - X) (inner ℝ (Y - X) X) Y ∧
      aff (Y - X) (inner ℝ (Y - X) X) X = 0 := by
    intro X Y hXY
    have : aff (Y - X) (inner ℝ (Y - X) X) Y = ‖Y - X‖ ^ 2 := by
      rw [aff, ← inner_sub_right, real_inner_self_eq_norm_sq]
    refine ⟨?_, by simp [aff]⟩
    rw [this]
    have := norm_pos_iff.2 (sub_ne_zero.2 hXY.symm)
    positivity
  have cyc := P.cyc_next h1 h2
  have cyc' := P.cyc_next e1 e2
  by_cases hc : P.Cyc r s e
  · obtain ⟨k1, k2⟩ := key (P.p (P.next r)) (P.p r) hCE.symm
    have hs : 0 < aff (P.p r - P.p (P.next r)) (inner ℝ (P.p r - P.p (P.next r)) (P.p (P.next r)))
        (P.p s) := by
      rw [h, aff_combo _ _ _ _ _ _ hab, k2, mul_zero, add_zero]; positivity
    refine absurd (P.between (a := r) (b := P.next r) (c := s) (e := e) cyc' ?_ hz ?_ k1 hs)
      (not_lt.2 k2.le)
    · simp only [Cyc, Fin.lt_def, ne_eq, Fin.ext_iff] at *; omega
    · rw [h, signedArea_combo_right _ _ _ hab]
      exact mul_ne_zero hb0.ne' he
  · obtain ⟨k1, k2⟩ := key (P.p r) (P.p (P.next r)) hCE
    have hs : 0 < aff (P.p (P.next r) - P.p r) (inner ℝ (P.p (P.next r) - P.p r) (P.p r))
        (P.p s) := by
      rw [h, aff_combo _ _ _ _ _ _ hab, k2, mul_zero, zero_add]; positivity
    refine absurd (P.between (a := s) (b := r) (c := P.next r) (e := e) ?_ cyc'
      (by rw [signedArea_rot]; exact hz) ?_ hs k1) (not_lt.2 k2.le)
    · simp only [Cyc, Fin.lt_def, ne_eq, Fin.ext_iff] at *; omega
    · rw [h, signedArea_combo_left _ _ _ hab]
      exact mul_ne_zero ha0.ne' he

/-- Two different sides meet only at common ends. -/
theorem edges_meet {q r : Fin P.m} (hqr : q ≠ r) {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hab' : a' + b' = 1)
    (h : a • P.p q + b • P.p (P.next q) = a' • P.p r + b' • P.p (P.next r)) :
    (r = P.next q ∧ a = 0 ∧ b' = 0) ∨ (q = P.next r ∧ b = 0 ∧ a' = 0) := by
  have hnn : P.next q ≠ P.next r := fun h => hqr (P.next_injective h)
  have hAB : P.p q ≠ P.p (P.next q) := P.p_ne (P.next_ne q).symm
  have hCE : P.p r ≠ P.p (P.next r) := P.p_ne (P.next_ne r).symm
  have zero : ∀ (X Y : Plane) (a b : ℝ), X ≠ Y → a + b = 1 →
      (X = a • X + b • Y → b = 0) ∧ (Y = a • X + b • Y → a = 0) := by
    intro X Y a b hXY hab
    obtain rfl : a = 1 - b := by linarith
    constructor
    · intro h
      have : b • (Y - X) = ((1 - b) • X + b • Y) - X := by module
      rw [← h, sub_self] at this
      exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hXY.symm)
    · intro h
      have : (1 - b) • (X - Y) = ((1 - b) • X + b • Y) - Y := by module
      rw [← h, sub_self] at this
      exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hXY)
  by_cases a0 : a = 0
  · have hx : P.p (P.next q) = a' • P.p r + b' • P.p (P.next r) := by
      rw [← h, a0, show b = 1 by linarith]; simp
    have hr : P.next q = r := by
      by_contra hr
      exact P.not_mem_side hr hnn ha' hb' hab' hx
    left
    refine ⟨hr.symm, a0, (zero _ _ _ _ hCE hab').1 ?_⟩
    rw [← hx, hr]
  by_cases b0 : b = 0
  · have hx : P.p q = a' • P.p r + b' • P.p (P.next r) := by
      rw [← h, b0, show a = 1 by linarith]; simp
    have hr : q = P.next r := by
      by_contra hr
      exact P.not_mem_side hqr hr ha' hb' hab' hx
    right
    refine ⟨hr, b0, (zero _ _ _ _ hCE hab').2 ?_⟩
    rw [← hx, hr]
  by_cases a0' : a' = 0
  · have hx : P.p (P.next r) = a • P.p q + b • P.p (P.next q) := by
      rw [h, a0', show b' = 1 by linarith]; simp
    have hr : P.next r = q := by
      by_contra hr
      exact P.not_mem_side hr hnn.symm ha hb hab hx
    exact absurd ((zero _ _ _ _ hAB hab).1 (by rw [← hx, hr])) b0
  by_cases b0' : b' = 0
  · have hx : P.p r = a • P.p q + b • P.p (P.next q) := by
      rw [h, b0', show a' = 1 by linarith]; simp
    have hr : r = P.next q := by
      by_contra hr
      exact P.not_mem_side hqr.symm hr ha hb hab hx
    exact absurd ((zero _ _ _ _ hAB hab).2 (by rw [← hx, hr])) a0
  exfalso
  have pa : 0 < a := lt_of_le_of_ne ha (Ne.symm a0)
  have pb : 0 < b := lt_of_le_of_ne hb (Ne.symm b0)
  have pa' : 0 < a' := lt_of_le_of_ne ha' (Ne.symm a0')
  have pb' : 0 < b' := lt_of_le_of_ne hb' (Ne.symm b0')
  obtain ⟨o, ho⟩ := P.interior_nonempty
  have o1 := P.area_next_pos q ho
  have o2 := P.area_next_pos r ho
  have p1 : 0 ≤ signedArea (P.p q) (P.p (P.next q)) (P.p r) := P.area_next_nonneg q (P.p_mem _)
  have p2 : 0 ≤ signedArea (P.p q) (P.p (P.next q)) (P.p (P.next r)) :=
    P.area_next_nonneg q (P.p_mem _)
  have z1 : a' * signedArea (P.p q) (P.p (P.next q)) (P.p r) +
      b' * signedArea (P.p q) (P.p (P.next q)) (P.p (P.next r)) = 0 := by
    have := congrArg (signedArea (P.p q) (P.p (P.next q))) h
    simp only [signedArea_eq_aff (P.p q)] at this
    rw [aff_combo _ _ _ _ _ _ hab, aff_combo _ _ _ _ _ _ hab'] at this
    simp only [← signedArea_eq_aff] at this
    rw [← this]; simp
  have y1 : signedArea (P.p q) (P.p (P.next q)) (P.p r) = 0 := by nlinarith
  have y2 : signedArea (P.p q) (P.p (P.next q)) (P.p (P.next r)) = 0 := by nlinarith
  have hn := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hd : 0 < inner ℝ (P.p (P.next q) - P.p q) (P.p (P.next r) - P.p r) := by
    have e : ‖P.p (P.next q) - P.p q‖ ^ 2 * signedArea (P.p r) (P.p (P.next r)) o =
        inner ℝ (P.p (P.next q) - P.p q) (P.p (P.next r) - P.p r) *
          signedArea (P.p q) (P.p (P.next q)) o := by
      rw [← real_inner_self_eq_norm_sq, inner_plane, inner_plane]
      set A := P.p q
      set B := P.p (P.next q)
      set C := P.p r
      set E := P.p (P.next r)
      simp only [signedArea, PiLp.sub_apply] at y1 y2 ⊢
      linear_combination (-(B 1 - A 1) * (o 1 - C 1) - (B 0 - A 0) * (o 0 - C 0)) * (y2 - y1) -
        ((B 0 - A 0) * (E 0 - C 0) + (B 1 - A 1) * (E 1 - C 1)) * y1
    have := mul_pos (pow_pos hn 2) o2
    rw [e] at this
    exact (mul_pos_iff_of_pos_right o1).1 this
  set w := P.p (P.next q) - P.p q with hw
  set x := a • P.p q + b • P.p (P.next q) with hx
  have ea : a = 1 - b := by linarith
  have ea' : a' = 1 - b' := by linarith
  have vA : aff w (inner ℝ w x) (P.p q) = -(b * ‖w‖ ^ 2) := by
    rw [aff, ← inner_sub_right, show P.p q - x = -(b • w) by rw [hx, hw, ea]; module,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have vB : aff w (inner ℝ w x) (P.p (P.next q)) = a * ‖w‖ ^ 2 := by
    rw [aff, ← inner_sub_right, show P.p (P.next q) - x = a • w by rw [hx, hw, ea]; module,
      inner_smul_right, real_inner_self_eq_norm_sq]
  have vC : aff w (inner ℝ w x) (P.p r) = -(b' * inner ℝ w (P.p (P.next r) - P.p r)) := by
    rw [aff, ← inner_sub_right,
      show P.p r - x = -(b' • (P.p (P.next r) - P.p r)) by rw [h, ea']; module,
      inner_neg_right, inner_smul_right]
  have vE : aff w (inner ℝ w x) (P.p (P.next r)) = a' * inner ℝ w (P.p (P.next r) - P.p r) := by
    rw [aff, ← inner_sub_right,
      show P.p (P.next r) - x = a' • (P.p (P.next r) - P.p r) by rw [h, ea']; module,
      inner_smul_right]
  have sA : aff w (inner ℝ w x) (P.p q) < 0 := by
    rw [vA]; have := mul_pos pb (pow_pos hn 2); linarith
  have sB : 0 < aff w (inner ℝ w x) (P.p (P.next q)) := by rw [vB]; positivity
  have sC : aff w (inner ℝ w x) (P.p r) < 0 := by rw [vC]; have := mul_pos pb' hd; linarith
  have sE : 0 < aff w (inner ℝ w x) (P.p (P.next r)) := by rw [vE]; positivity
  have n1 : r ≠ P.next q := fun h => by rw [h] at sC; linarith
  have n2 : P.next r ≠ q := fun h => by rw [h] at sE; linarith
  have c1 := P.cyc_next hqr.symm n1
  have c2 := P.cyc_next n2 hnn.symm
  have c3 := P.cyc_next hqr n2.symm
  have c4 := P.cyc_next n1.symm hnn
  refine P.no_alternation (q := P.next q) (r := r) (s := P.next r) (t := q) ?_ ?_ sB sC.le sE sA.le
  all_goals
    simp only [Cyc, Fin.lt_def] at *; omega

end MarkedConvexPolygon

end LinearConstraintsConnectedFibresAllDrawings
