/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Polygon
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Angles seen from a point

Signed angles add up to a multiple of `2π` around a closed loop, seen from a point that is not one
of its vertices. The boundary of the polygon turns once around an interior point. For triangles the
corrected angle `cang` is used, which is zero instead of `π` for opposite vectors. With it a
positively oriented triangle turns once around the points of its interior, half a time around the
points of its open sides, and not at all around the points outside the closed triangle.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Real

/-- The complex number of a plane vector. -/
def toC (a : Plane) : ℂ := ⟨a 0, a 1⟩

theorem toC_ne {a : Plane} (h : a ≠ 0) : toC a ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  exact h (plane_ext h1 h2)

/-- The unit complex number in the direction of a vector. -/
def dirC (a : Plane) : ℂ := toC a / ‖toC a‖

theorem dirC_ne {a : Plane} (h : a ≠ 0) : dirC a ≠ 0 :=
  div_ne_zero (toC_ne h) (by exact_mod_cast (norm_pos_iff.2 (toC_ne h)).ne')

theorem angle_arg (a b : Plane) :
    signedAngle a b = Complex.arg ((starRingEnd ℂ) (toC a) * toC b) := by
  rw [signedAngle]
  congr 1
  apply Complex.ext <;> simp [toC] <;> ring

theorem exp_angle {a b : Plane} (ha : a ≠ 0) (hb : b ≠ 0) :
    Complex.exp (signedAngle a b * Complex.I) = dirC b / dirC a := by
  have hA := toC_ne ha
  have hB := toC_ne hb
  have nA : (‖toC a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hA).ne'
  have nB : (‖toC b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hB).ne'
  have h := Complex.norm_mul_exp_arg_mul_I ((starRingEnd ℂ) (toC a) * toC b)
  rw [← angle_arg, norm_mul, Complex.norm_conj] at h
  have hc : (starRingEnd ℂ) (toC a) * toC a = (‖toC a‖ : ℂ) ^ 2 := by
    rw [Complex.conj_mul']
  push_cast at h
  rw [dirC, dirC]
  have h2 : Complex.exp (signedAngle a b * Complex.I) =
      (starRingEnd ℂ) (toC a) * toC b / (‖toC a‖ * ‖toC b‖) := by
    rw [eq_div_iff (mul_ne_zero nA nB), ← h]; ring
  rw [h2, div_div_div_eq, div_eq_div_iff (mul_ne_zero nA nB) (mul_ne_zero nB hA)]
  linear_combination (toC b * ‖toC b‖) * hc

theorem exists_int_of_exp {x : ℝ} (h : Complex.exp (x * Complex.I) = 1) :
    ∃ n : ℤ, x = n * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (x : ℂ) = n * (2 * π) := by
    have h2 : (x : ℂ) * Complex.I = (n * (2 * π)) * Complex.I := by rw [hn]; ring
    exact mul_right_cancel₀ Complex.I_ne_zero h2
  exact_mod_cast this

theorem angle_mem (a b : Plane) : signedAngle a b ∈ Ioc (-π) π := Complex.arg_mem_Ioc _

theorem angle_pos_iff (a b : Plane) :
    (0 < a 0 * b 1 - a 1 * b 0 → 0 < signedAngle a b ∧ signedAngle a b < π) ∧
    (a 0 * b 1 - a 1 * b 0 < 0 → signedAngle a b < 0) := by
  constructor
  · intro h
    have h1 : 0 < Real.sin (signedAngle a b) := by
      rw [signedAngle, Complex.sin_arg]
      exact div_pos h (norm_pos_iff.2 fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)
    have h2 := angle_mem a b
    constructor
    · by_contra h3
      exact absurd h1 (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h3) h2.1.le))
    · refine lt_of_le_of_ne h2.2 fun h3 => ?_
      rw [h3, Real.sin_pi] at h1; exact lt_irrefl _ h1
  · intro h
    exact Complex.arg_neg_iff.2 h

/-- The signed angle, with the value zero instead of `π` for opposite vectors. -/
def cang (a b : Plane) : ℝ := if signedAngle a b = π then 0 else signedAngle a b

theorem cang_symm (a b : Plane) : cang b a = -cang a b := by
  have h : signedAngle b a = if signedAngle a b = π then π else -signedAngle a b := by
    rw [angle_arg, angle_arg, ← Complex.arg_conj]
    congr 1
    simp [mul_comm]
  have hp := Real.pi_pos
  have h2 := angle_mem a b
  unfold cang
  rw [h]
  by_cases h1 : signedAngle a b = π
  · simp [h1]
  · simp only [h1, ite_false]
    rw [ite_eq_right]
    intro h3
    linarith [h2.1]

theorem cang_self (a : Plane) : cang a a = 0 := by
  have := cang_symm a a
  linarith

theorem cang_zero_left (b : Plane) : cang 0 b = 0 := by
  have : signedAngle 0 b = 0 := by
    rw [angle_arg]
    have : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
    simp [this]
  simp [cang, this]

theorem cang_zero_right (b : Plane) : cang b 0 = 0 := by
  rw [cang_symm, cang_zero_left, neg_zero]

theorem cang_of_ne {a b : Plane} (h : signedAngle a b ≠ π) : cang a b = signedAngle a b := by
  simp [cang, h]

theorem cang_of_pos {a b : Plane} (h : 0 < a 0 * b 1 - a 1 * b 0) :
    cang a b = signedAngle a b ∧ 0 < cang a b ∧ cang a b < π := by
  have h1 := (angle_pos_iff a b).1 h
  rw [cang_of_ne h1.2.ne]
  exact ⟨rfl, h1⟩

/-- The total corrected angle of a triangle, seen from `p`. -/
def triAngle (p a b c : Plane) : ℝ :=
  cang (a - p) (b - p) + cang (b - p) (c - p) + cang (c - p) (a - p)

theorem triAngle_rot (p a b c : Plane) : triAngle p a b c = triAngle p b c a := by
  unfold triAngle; ring

theorem cross_eq (p a b : Plane) :
    (a - p) 0 * (b - p) 1 - (a - p) 1 * (b - p) 0 = signedArea a b p := by
  simp only [signedArea, PiLp.sub_apply]; ring

/-- Opposite vectors come from a point of the open segment. -/
theorem opposite_of_angle {p a b : Plane} (h : signedAngle (a - p) (b - p) = π) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ p = s • a + (1 - s) • b := by
  rw [signedAngle, Complex.arg_eq_pi_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  set x := a - p with hx
  set y := b - p with hy
  have hx2 : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra h0
    have e0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have e1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [e0, e1] at h1; simp at h1
  set d := -(x 0 * y 0 + x 1 * y 1) with hd
  have hdpos : 0 < d := by linarith
  set N := x 0 ^ 2 + x 1 ^ 2 with hN
  have ey0 : N * y 0 = -d * x 0 := by rw [hN, hd]; linear_combination (-x 1) * h2
  have ey1 : N * y 1 = -d * x 1 := by rw [hN, hd]; linear_combination (x 0) * h2
  refine ⟨d / (d + N), by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
  have hab : a = x + p := by rw [hx]; abel
  have hbb : b = y + p := by rw [hy]; abel
  have hdN : d + N ≠ 0 := by positivity
  rw [hab, hbb]
  apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp
  · linear_combination (-1 : ℝ) * ey0
  · linear_combination (-1 : ℝ) * ey1

/-- The angle between the directions to the ends of a segment, seen from its open part, is `π`. -/
theorem angle_of_between {a b : Plane} (hab : a ≠ b) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    signedAngle (a - (s • a + (1 - s) • b)) (b - (s • a + (1 - s) • b)) = π := by
  have e1 : a - (s • a + (1 - s) • b) = (1 - s) • (a - b) := by module
  have e2 : b - (s • a + (1 - s) • b) = -(s • (a - b)) := by module
  rw [e1, e2, signedAngle, Complex.arg_eq_pi_iff]
  have : 0 < (a - b) 0 ^ 2 + (a - b) 1 ^ 2 := by
    by_contra h
    apply hab
    have h0 : (a - b) 0 = 0 := by nlinarith [sq_nonneg ((a - b) 0), sq_nonneg ((a - b) 1)]
    have h1 : (a - b) 1 = 0 := by nlinarith [sq_nonneg ((a - b) 0), sq_nonneg ((a - b) 1)]
    exact sub_eq_zero.1 (plane_ext h0 h1)
  have hs : 0 < (1 - s) * s := mul_pos (by linarith) h0
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · nlinarith [mul_pos hs this]
  · ring

section Triangle

variable {p a b c : Plane} (hA : 0 < signedArea a b c)
include hA

theorem angle_sum_int (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p) :
    ∃ n : ℤ, signedAngle (a - p) (b - p) + signedAngle (b - p) (c - p) +
      signedAngle (c - p) (a - p) = n * (2 * π) := by
  have ha := sub_ne_zero.2 ha
  have hb := sub_ne_zero.2 hb
  have hc := sub_ne_zero.2 hc
  apply exists_int_of_exp
  push_cast
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, exp_angle ha hb, exp_angle hb hc,
    exp_angle hc ha]
  have := dirC_ne ha
  have := dirC_ne hb
  have := dirC_ne hc
  field_simp

/-- Seen from a corner of a positively oriented triangle the angle is between `0` and `π`. -/
theorem triAngle_corner : triAngle a a b c = signedAngle (b - a) (c - a) ∧
    0 < triAngle a a b c ∧ triAngle a a b c < π := by
  have h : 0 < (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0 := by
    rw [cross_eq, ← signedArea_rot]; exact hA
  have := cang_of_pos h
  simp only [triAngle, sub_self, cang_zero_left, cang_zero_right, zero_add, add_zero]
  exact this

theorem triAngle_side {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (hp : p = s • a + (1 - s) • b) :
    triAngle p a b c = π := by
  have hab : a ≠ b := by rintro rfl; simp only [signedArea] at hA; linarith
  have hπ : signedAngle (a - p) (b - p) = π := by rw [hp]; exact angle_of_between hab h0 h1
  have e1 : signedArea b c p = s * signedArea a b c := by
    rw [hp]; simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : signedArea c a p = (1 - s) * signedArea a b c := by
    rw [hp]; simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k1 := cang_of_pos (a := b - p) (b := c - p) (by rw [cross_eq, e1]; positivity)
  have k2 := cang_of_pos (a := c - p) (b := a - p)
    (by rw [cross_eq, e2]; exact mul_pos (by linarith) hA)
  have e3 : signedArea a b p = 0 := by
    rw [hp]; simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have na : a ≠ p := by
    rintro rfl; rw [signedArea_self_right] at e2
    have := mul_pos (show 0 < 1 - s by linarith) hA; linarith
  have nb : b ≠ p := by
    rintro rfl; rw [signedArea_self_left] at e1; have := mul_pos h0 hA; linarith
  have nc : c ≠ p := by rintro rfl; linarith
  obtain ⟨n, hn⟩ := angle_sum_int hA na nb nc
  have hc0 : cang (a - p) (b - p) = 0 := by simp [cang, hπ]
  rw [triAngle, hc0, k1.1, k2.1]
  rw [k1.1] at k1
  rw [k2.1] at k2
  rw [hπ] at hn
  have hp := Real.pi_pos
  have hn1 : n = 1 := by
    have h1 : (0 : ℝ) < n := by
      by_contra h
      have : (n : ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith [k1.2.1, k2.2.1]
    have h2 : (n : ℝ) < 2 := by
      by_contra h
      have : 2 * (2 * π) ≤ (n : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      linarith [k1.2.2, k2.2.2]
    have h1 : 0 < n := by exact_mod_cast h1
    have h2 : n < 2 := by exact_mod_cast h2
    omega
  rw [hn1] at hn
  push_cast at hn
  linarith

theorem triAngle_inside (h1 : 0 < signedArea a b p) (h2 : 0 < signedArea b c p)
    (h3 : 0 < signedArea c a p) : triAngle p a b c = 2 * π := by
  have k1 := cang_of_pos (a := a - p) (b := b - p) (by rw [cross_eq]; exact h1)
  have k2 := cang_of_pos (a := b - p) (b := c - p) (by rw [cross_eq]; exact h2)
  have k3 := cang_of_pos (a := c - p) (b := a - p) (by rw [cross_eq]; exact h3)
  have na : a ≠ p := by rintro rfl; simp at h1
  have nb : b ≠ p := by rintro rfl; simp at h1
  have nc : c ≠ p := by rintro rfl; simp at h2
  obtain ⟨n, hn⟩ := angle_sum_int hA na nb nc
  rw [triAngle, k1.1, k2.1, k3.1]
  rw [k1.1] at k1
  rw [k2.1] at k2
  rw [k3.1] at k3
  have hp := Real.pi_pos
  have hn1 : n = 1 := by
    have h1 : (0 : ℝ) < n := by
      by_contra h
      have : (n : ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith [k1.2.1, k2.2.1, k3.2.1]
    have h2 : (n : ℝ) < 2 := by
      by_contra h
      have : 2 * (2 * π) ≤ (n : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      linarith [k1.2.2, k2.2.2, k3.2.2]
    have h1 : 0 < n := by exact_mod_cast h1
    have h2 : n < 2 := by exact_mod_cast h2
    omega
  rw [hn1] at hn
  push_cast at hn
  linarith

/-- Seen from a point on the outer side of the line of one side, the total angle is zero. -/
theorem triAngle_outside (h : signedArea a b p < 0) : triAngle p a b c = 0 := by
  have hsum : signedArea a b p + signedArea b c p + signedArea c a p = signedArea a b c := by
    simp only [signedArea]; ring
  have na : a ≠ p := by rintro rfl; simp at h
  have nb : b ≠ p := by rintro rfl; simp at h
  have nc : c ≠ p := by rintro rfl; linarith
  obtain ⟨n, hn⟩ := angle_sum_int hA na nb nc
  -- no angle is `π`
  have o1 : signedAngle (a - p) (b - p) ≠ π := fun h' => by
    obtain ⟨s, -, -, hp⟩ := opposite_of_angle h'
    rw [hp] at h
    simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    ring_nf at h; exact lt_irrefl _ h
  have o2 : signedAngle (b - p) (c - p) ≠ π := fun h' => by
    obtain ⟨s, h0, h1, hp⟩ := opposite_of_angle h'
    have : signedArea a b p = (1 - s) * signedArea a b c := by
      rw [hp]; simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have := mul_pos (show 0 < 1 - s by linarith) hA
    linarith
  have o3 : signedAngle (c - p) (a - p) ≠ π := fun h' => by
    obtain ⟨s, h0, h1, hp⟩ := opposite_of_angle h'
    have : signedArea a b p = s * signedArea a b c := by
      rw [hp]; simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have := mul_pos h0 hA
    linarith
  have r1 := angle_mem (a - p) (b - p)
  have r2 := angle_mem (b - p) (c - p)
  have r3 := angle_mem (c - p) (a - p)
  have l1 := lt_of_le_of_ne r1.2 o1
  have l2 := lt_of_le_of_ne r2.2 o2
  have l3 := lt_of_le_of_ne r3.2 o3
  have neg1 := (angle_pos_iff (a - p) (b - p)).2 (by rw [cross_eq]; exact h)
  have hpos : 0 < signedArea b c p ∨ 0 < signedArea c a p := by
    by_contra h'
    push Not at h'
    linarith [h'.1, h'.2]
  have hp := Real.pi_pos
  have hrange : -(2 * π) < signedAngle (a - p) (b - p) + signedAngle (b - p) (c - p) +
      signedAngle (c - p) (a - p) := by
    rcases hpos with h' | h'
    · have := ((angle_pos_iff (b - p) (c - p)).1 (by rw [cross_eq]; exact h')).1
      linarith [r1.1, r3.1]
    · have := ((angle_pos_iff (c - p) (a - p)).1 (by rw [cross_eq]; exact h')).1
      linarith [r1.1, r2.1]
  rw [triAngle, cang_of_ne o1, cang_of_ne o2, cang_of_ne o3]
  have hn0 : n = 0 := by
    have h1 : (-1 : ℝ) < n := by
      by_contra h
      have : (n : ℝ) * (2 * π) ≤ (-1) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      linarith
    have h2 : (n : ℝ) < 1 := by
      by_contra h
      have : 1 * (2 * π) ≤ (n : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      linarith
    have h1 : -1 < n := by exact_mod_cast h1
    have h2 : n < 1 := by exact_mod_cast h2
    omega
  rw [hn, hn0]; simp

/-- The total angle is nonnegative, and it is zero unless the point is in the closed triangle. -/
theorem triAngle_nonneg : 0 ≤ triAngle p a b c ∧ (triAngle p a b c ≠ 0 →
    0 ≤ signedArea a b p ∧ 0 ≤ signedArea b c p ∧ 0 ≤ signedArea c a p) := by
  have hA' : 0 < signedArea b c a := by rw [← signedArea_rot]; exact hA
  have hA'' : 0 < signedArea c a b := by rw [← signedArea_rot]; exact hA'
  have hp := Real.pi_pos
  by_cases h1 : signedArea a b p < 0
  · rw [triAngle_outside hA h1]; exact ⟨le_rfl, fun h => absurd rfl h⟩
  by_cases h2 : signedArea b c p < 0
  · rw [triAngle_rot, triAngle_outside hA' h2]; exact ⟨le_rfl, fun h => absurd rfl h⟩
  by_cases h3 : signedArea c a p < 0
  · rw [← triAngle_rot, triAngle_outside hA'' h3]; exact ⟨le_rfl, fun h => absurd rfl h⟩
  push Not at h1 h2 h3
  refine ⟨?_, fun _ => ⟨h1, h2, h3⟩⟩
  have key : ∀ x y : Plane, 0 ≤ (x) 0 * (y) 1 - (x) 1 * (y) 0 → 0 ≤ cang x y := by
    intro x y h
    unfold cang
    split_ifs
    · exact le_rfl
    · exact Complex.arg_nonneg_iff.2 h
  have := key _ _ (by rw [cross_eq p a b]; exact h1)
  have := key _ _ (by rw [cross_eq p b c]; exact h2)
  have := key _ _ (by rw [cross_eq p c a]; exact h3)
  unfold triAngle
  linarith

end Triangle

/-! ### The boundary of the polygon -/

namespace MarkedConvexPolygon

variable (P : MarkedConvexPolygon)

/-- The boundary turns once around an interior point. -/
theorem boundary_angle {o : Plane} (ho : o ∈ interior P.carrier) :
    ∑ q, signedAngle (P.p q - o) (P.p (P.next q) - o) = 2 * π := by
  have hm := P.three_le
  have hπ := Real.pi_pos
  let ix : ℕ → Fin P.m := fun k => ⟨k % P.m, Nat.mod_lt _ (by omega)⟩
  have hnext : ∀ k, P.next (ix k) = ix (k + 1) := fun k => Fin.ext (by
    change (k % P.m + 1) % P.m = (k + 1) % P.m
    rw [Nat.mod_add_mod])
  have hne : ∀ q, P.p q - o ≠ 0 := fun q => by
    rw [sub_ne_zero]
    rintro rfl
    have := P.area_next_pos q ho
    simp at this
  let θ : ℕ → ℝ := fun k => signedAngle (P.p (ix k) - o) (P.p (ix (k + 1)) - o)
  have hθ : ∀ k, 0 < θ k ∧ θ k < π := fun k => by
    refine (angle_pos_iff _ _).1 ?_
    rw [cross_eq, ← hnext]
    exact P.area_next_pos _ ho
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, θ j
  have hS : ∀ k, S (k + 1) = S k + θ k := fun k => Finset.sum_range_succ _ _
  have hS0 : S 0 = 0 := by simp [S]
  have hexp : ∀ k,
      Complex.exp (S k * Complex.I) = dirC (P.p (ix k) - o) / dirC (P.p (ix 0) - o) := by
    intro k
    induction k with
    | zero => rw [hS0, div_self (dirC_ne (hne _))]; simp
    | succ k ih =>
      rw [hS]
      push_cast
      rw [add_mul, Complex.exp_add, ih, exp_angle (hne _) (hne _)]
      have := dirC_ne (hne (ix k))
      have := dirC_ne (hne (ix 0))
      field_simp
  -- the sign of the sine
  let U : ℕ → ℝ := fun k => signedArea o (P.p (ix 0)) (P.p (ix k))
  have hU : ∀ k, (0 < U k → 0 < Real.sin (S k)) ∧ (U k ≤ 0 → Real.sin (S k) ≤ 0) := by
    intro k
    have h1 : Real.sin (S k) = (dirC (P.p (ix k) - o) / dirC (P.p (ix 0) - o)).im := by
      rw [← hexp k, Complex.exp_ofReal_mul_I_im]
    have hA := toC_ne (hne (ix 0))
    have hB := toC_ne (hne (ix k))
    have h2 : (dirC (P.p (ix k) - o) / dirC (P.p (ix 0) - o)).im =
        U k * (‖toC (P.p (ix k) - o)‖ * ‖toC (P.p (ix 0) - o)‖)⁻¹ := by
      set A := toC (P.p (ix 0) - o) with hAd
      set B := toC (P.p (ix k) - o) with hBd
      have nA := (norm_pos_iff.2 hA).ne'
      have nB := (norm_pos_iff.2 hB).ne'
      have e1 : dirC (P.p (ix k) - o) / dirC (P.p (ix 0) - o) =
          (((‖A‖ * ‖B‖)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) A * B) := by
        rw [dirC, dirC, ← hAd, ← hBd]
        have nA' : (‖A‖ : ℂ) ≠ 0 := by exact_mod_cast nA
        have nB' : (‖B‖ : ℂ) ≠ 0 := by exact_mod_cast nB
        have hc : (starRingEnd ℂ) A * A = (‖A‖ : ℂ) ^ 2 := by rw [Complex.conj_mul']
        push_cast
        field_simp
        linear_combination (-1 : ℂ) * hc
      rw [e1, Complex.im_ofReal_mul]
      have e2 : ((starRingEnd ℂ) A * B).im = U k := by
        rw [hAd, hBd]
        simp only [U, toC, signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          PiLp.sub_apply]
        ring
      rw [e2, mul_comm (‖A‖)]; ring
    have hpos : 0 < (‖toC (P.p (ix k) - o)‖ * ‖toC (P.p (ix 0) - o)‖)⁻¹ :=
      inv_pos.2 (mul_pos (norm_pos_iff.2 hB) (norm_pos_iff.2 hA))
    rw [h1, h2]
    exact ⟨fun h => mul_pos h hpos, fun h => mul_nonpos_of_nonpos_of_nonneg h hpos.le⟩
  have hU0 : U 0 = 0 := by simp [U]
  have hU1 : 0 < U 1 := by
    change 0 < signedArea o (P.p (ix 0)) (P.p (ix (0 + 1)))
    rw [← hnext, signedArea_rot]
    exact P.area_next_pos _ ho
  have step : ∀ k, 1 ≤ k → k < P.m → (0 < U k ∧ 0 < S k ∧ S k < π) ∨
      (U k ≤ 0 ∧ π ≤ S k ∧ S k ≤ 2 * π) := by
    intro k hk1 hk
    induction k, hk1 using Nat.le_induction with
    | base =>
      left
      refine ⟨hU1, ?_⟩
      rw [show (1 : ℕ) = 0 + 1 by rfl, hS, hS0, zero_add]
      exact hθ 0
    | succ k hk1 ih =>
      have ih := ih (by omega)
      have t := hθ k
      rw [hS]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · by_cases h : 0 < U (k + 1)
        · left
          have hs := (hU (k + 1)).1 h
          rw [hS] at hs
          refine ⟨h, by linarith, ?_⟩
          by_contra h4
          push Not at h4
          have : 0 ≤ Real.sin (S k + θ k - π) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
        · right
          push Not at h
          have hs := (hU (k + 1)).2 h
          rw [hS] at hs
          refine ⟨h, ?_, by linarith⟩
          by_contra h4
          push Not at h4
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < S k + θ k by linarith) h4
          linarith
      · right
        have hk2 : 2 ≤ k := by
          by_contra h
          have : k = 1 := by omega
          rw [this] at h1; linarith
        have h : U (k + 1) ≤ 0 := by
          by_contra h
          push Not at h
          simp only [U, signedArea_eq_aff o] at h h1 hU1 hU0
          have v0 : (ix 0).val = 0 := by change 0 % P.m = 0; simp
          have v1 : (ix 1).val = 1 := Nat.mod_eq_of_lt (by omega)
          have vk : (ix k).val = k := Nat.mod_eq_of_lt (by omega)
          have vk1 : (ix (k + 1)).val = k + 1 := Nat.mod_eq_of_lt (by omega)
          refine P.no_alternation (q := ix 1) (r := ix k) (s := ix (k + 1)) (t := ix 0) ?_ ?_
            hU1 h1 h hU0.le
          all_goals simp only [Cyc, Fin.lt_def, v0, v1, vk, vk1]; omega
        have hs := (hU (k + 1)).2 h
        rw [hS] at hs
        refine ⟨h, by linarith, ?_⟩
        by_contra h4
        push Not at h4
        have := Real.sin_pos_of_pos_of_lt_pi (show 0 < S k + θ k - 2 * π by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at this
        linarith
  have hsum : ∑ q, signedAngle (P.p q - o) (P.p (P.next q) - o) = S P.m := by
    rw [show S P.m = ∑ q : Fin P.m, θ q from (Fin.sum_univ_eq_sum_range θ P.m).symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : ix q = q := Fin.ext (Nat.mod_eq_of_lt q.2)
    change _ = signedAngle (P.p (ix q) - o) (P.p (ix (q + 1)) - o)
    rw [← hnext, hq]
  rw [hsum]
  have hper : ix P.m = ix 0 := Fin.ext (by change P.m % P.m = 0 % P.m; simp)
  obtain ⟨n, hn⟩ := exists_int_of_exp (x := S P.m) (by
    rw [hexp, hper, div_self (dirC_ne (hne _))])
  have h1 := step (P.m - 1) (by omega) (by omega)
  have h2 := hS (P.m - 1)
  rw [show P.m - 1 + 1 = P.m by omega] at h2
  have t := hθ (P.m - 1)
  have hpos : 0 < S P.m ∧ S P.m < 3 * π := by
    rcases h1 with h | h <;> constructor <;> linarith [h.2.1, h.2.2]
  rw [hn] at hpos ⊢
  have hn1 : n = 1 := by
    have h1 : (0 : ℝ) < n := by
      by_contra h
      have : (n : ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith [hpos.1]
    have h2 : (n : ℝ) < 2 := by
      by_contra h
      have : 2 * (2 * π) ≤ (n : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      linarith [hpos.2]
    have h1 : 0 < n := by exact_mod_cast h1
    have h2 : n < 2 := by exact_mod_cast h2
    omega
  rw [hn1]; simp

theorem boundary_cang {o : Plane} (ho : o ∈ interior P.carrier) :
    ∑ q, cang (P.p q - o) (P.p (P.next q) - o) = 2 * π := by
  rw [← P.boundary_angle ho]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine (cang_of_pos ?_).1
  rw [cross_eq]; exact P.area_next_pos q ho

end MarkedConvexPolygon

end LinearConstraintsConnectedFibresAllDrawings
