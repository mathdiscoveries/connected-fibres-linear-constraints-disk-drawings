/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Faces
public import LinearConstraintsConnectedFibresAllDrawings.Angle

/-!
# Spirals of nested triangles

Start with a counterclockwise triangle `p, q, r` that has the segment from `0` to `e` in its
interior, with `q` on the left and `r` on the right of the line through `0` and `e`. Points are
inserted one at a time, each in the interior of the current triangle. The new point replaces the
oldest corner, and the new triangle has the segment in its interior again. The side of the line on
which each new point lies can be prescribed, provided no three consecutive points in the sequence
beginning with `q, r` lie on the same side.
The turn of the spiral around `0` is the change in the signed angle in `(-π, π]` from `e` to
the newest point, plus `2π` for each step from the left side to the right side. Starting on the
right, a block of four steps has two such steps if the side changes at every step, and one for the
sides right, left, left, right.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter
open scoped Real

/-- `s` lies in the open triangle with the corners `p, q, r` in counterclockwise order. -/
def Inside (p q r s : Plane) : Prop :=
  0 < signedArea s q r ∧ 0 < signedArea p s r ∧ 0 < signedArea p q s

theorem Inside.area {p q r s : Plane} (h : Inside p q r s) : 0 < signedArea p q r := by
  rw [signedArea_split p q r s]; linarith [h.1, h.2.1, h.2.2]

theorem continuous_signedArea {Z : Type*} [TopologicalSpace Z] {f g h : Z → Plane}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun z => signedArea (f z) (g z) (h z) := by
  unfold signedArea; fun_prop

/-- Both `0` and `e` lie in the open triangle with the counterclockwise corners `p, q, r`. -/
def Good (e p q r : Plane) : Prop := Inside p q r 0 ∧ Inside p q r e

/-- A step that is always possible: the oldest corner moves a little towards the origin. The new
point is on the same side of every line through the origin as this corner. -/
theorem slow_step {e p q r : Plane} (h : Good e p q r) :
    ∃ z, Inside p q r z ∧ Good e q r z ∧ ∃ t : ℝ, 0 < t ∧ z = t • p := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
  have ev : ∀ᶠ t : ℝ in 𝓝 1, 0 < signedArea e r (t • p) ∧ 0 < signedArea q e (t • p) := by
    have h1 : Continuous fun t : ℝ => signedArea e r (t • p) :=
      continuous_signedArea continuous_const continuous_const (by fun_prop)
    have h2 : Continuous fun t : ℝ => signedArea q e (t • p) :=
      continuous_signedArea continuous_const continuous_const (by fun_prop)
    refine (h1.tendsto 1 |>.eventually (lt_mem_nhds ?_)).and
      (h2.tendsto 1 |>.eventually (lt_mem_nhds ?_))
    · rw [one_smul, ← signedArea_rot]; exact b2
    · rw [one_smul, ← signedArea_rot]; exact b3
  obtain ⟨t, ⟨h1, h2⟩, h3, h4⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have e1 : signedArea (t • p) q r = t * signedArea p q r + (1 - t) * signedArea 0 q r := by
    simp only [signedArea, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
  have e2 : signedArea p (t • p) r = (1 - t) * signedArea p 0 r := by
    simp only [signedArea, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
  have e3 : signedArea p q (t • p) = (1 - t) * signedArea p q 0 := by
    simp only [signedArea, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
  have e4 : signedArea 0 r (t • p) = t * signedArea p 0 r := by
    simp only [signedArea, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
  have e5 : signedArea q 0 (t • p) = t * signedArea p q 0 := by
    simp only [signedArea, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
  have h4' : 0 < 1 - t := by linarith
  have ha : 0 < signedArea p q r := Inside.area ⟨a1, a2, a3⟩
  refine ⟨t • p, ⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, h1, h2, ?_⟩, t, h3, rfl⟩
  · rw [e1]; positivity
  · rw [e2]; positivity
  · rw [e3]; positivity
  · rw [e4]; positivity
  · rw [e5]; positivity
  · rw [← signedArea_rot]; exact a1
  · rw [← signedArea_rot]; exact b1

/-- If the two newest corners are on different sides of the line of the segment, then the new point
can be put near this line, on the side of it that `σ` prescribes. -/
theorem side_step {e p q r : Plane} {τ σ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hσ : σ = 1 ∨ σ = -1)
    (h : Good e p q r) (hr : 0 < τ * cr e r) (hq : τ * cr e q < 0) :
    ∃ z, Inside p q r z ∧ Good e q r z ∧ 0 < σ * cr e z := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
  have he : e ≠ 0 := by rintro rfl; simp [cr] at hr
  have hee : 0 < e 0 * e 0 + e 1 * e 1 := by rw [← inner_plane]; exact real_inner_self_pos.2 he
  -- a point of the line
  obtain ⟨z₀, ⟨c1, c2, c3⟩, ⟨⟨d1, d2, d3⟩, g1, g2, g3⟩, c5⟩ : ∃ z, Inside p q r z ∧
      Good e q r z ∧ cr e z = 0 := by
    have near : ∀ x : ℝ, Inside p q r (x • e) → ∀ᶠ y : ℝ in 𝓝 x, Inside p q r (y • e) := by
      rintro x ⟨h1, h2, h3⟩
      have k1 : Continuous fun y : ℝ => signedArea (y • e) q r :=
        continuous_signedArea (by fun_prop) continuous_const continuous_const
      have k2 : Continuous fun y : ℝ => signedArea p (y • e) r :=
        continuous_signedArea continuous_const (by fun_prop) continuous_const
      have k3 : Continuous fun y : ℝ => signedArea p q (y • e) :=
        continuous_signedArea continuous_const continuous_const (by fun_prop)
      exact (k1.tendsto x |>.eventually (lt_mem_nhds h1)).and
        ((k2.tendsto x |>.eventually (lt_mem_nhds h2)).and
          (k3.tendsto x |>.eventually (lt_mem_nhds h3)))
    have k1 : ∀ x : ℝ, signedArea 0 r (x • e) = -x * cr e r := fun x => by
      simp only [signedArea, cr, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
    have k2 : ∀ x : ℝ, signedArea q 0 (x • e) = x * cr e q := fun x => by
      simp only [signedArea, cr, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
    have k3 : ∀ x : ℝ, signedArea e r (x • e) = (1 - x) * cr e r := fun x => by
      simp only [signedArea, cr, PiLp.smul_apply, smul_eq_mul]; ring
    have k4 : ∀ x : ℝ, signedArea q e (x • e) = (x - 1) * cr e q := fun x => by
      simp only [signedArea, cr, PiLp.smul_apply, smul_eq_mul]; ring
    have k6 : ∀ x : ℝ, cr e (x • e) = 0 := fun x => by
      simp only [cr, PiLp.smul_apply, smul_eq_mul]; ring
    have a1' : 0 < signedArea q r 0 := by rw [← signedArea_rot]; exact a1
    have b1' : 0 < signedArea q r e := by rw [← signedArea_rot]; exact b1
    rcases hτ with rfl | rfl
    · obtain ⟨x, hx, hx0⟩ := (((near 0 (by rw [zero_smul]; exact ⟨a1, a2, a3⟩)).filter_mono
        (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin).exists
      have hx0 : x < 0 := hx0
      rw [one_mul] at hr hq
      refine ⟨x • e, hx, ⟨⟨?_, ?_, a1'⟩, ?_, ?_, b1'⟩, k6 x⟩
      · rw [k1]; nlinarith
      · rw [k2]; nlinarith
      · rw [k3]; nlinarith
      · rw [k4]; nlinarith
    · obtain ⟨x, hx, hx0⟩ := (((near 1 (by rw [one_smul]; exact ⟨b1, b2, b3⟩)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 1))).and self_mem_nhdsWithin).exists
      have hx0 : 1 < x := hx0
      refine ⟨x • e, hx, ⟨⟨?_, ?_, a1'⟩, ?_, ?_, b1'⟩, k6 x⟩
      · rw [k1]; nlinarith
      · rw [k2]; nlinarith
      · rw [k3]; nlinarith
      · rw [k4]; nlinarith
  -- move it off the line
  let w : Plane := σ • !₂[-e 1, e 0]
  have hc : Continuous fun δ : ℝ => z₀ + δ • w := by fun_prop
  have h0 : z₀ + (0 : ℝ) • w = z₀ := by rw [zero_smul, add_zero]
  have ev : ∀ {F : Plane → ℝ}, Continuous F → 0 < F z₀ → ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < F (z₀ + δ • w) :=
    fun {F} hF hp => ((hF.comp hc).tendsto 0 |>.eventually (lt_mem_nhds (by
      change 0 < F (z₀ + (0 : ℝ) • w); rwa [h0]))).filter_mono nhdsWithin_le_nhds
  have s1 : ∀ a b : Plane, Continuous fun z => signedArea z a b := fun a b =>
    continuous_signedArea continuous_id continuous_const continuous_const
  have s2 : ∀ a b : Plane, Continuous fun z => signedArea a z b := fun a b =>
    continuous_signedArea continuous_const continuous_id continuous_const
  have s3 : ∀ a b : Plane, Continuous fun z => signedArea a b z := fun a b =>
    continuous_signedArea continuous_const continuous_const continuous_id
  obtain ⟨δ, ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, hδ⟩ :=
    (((((((ev (s1 q r) c1).and (ev (s2 p r) c2)).and (ev (s3 p q) c3)).and
      (ev (s3 0 r) d1)).and (ev (s3 q 0) d2)).and (ev (s3 e r) g1)).and (ev (s3 q e) g2)
      |>.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  refine ⟨z₀ + δ • w, ⟨m1, m2, m3⟩, ⟨⟨m4, m5, d3⟩, m6, m7, g3⟩, ?_⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have : σ * cr e (z₀ + δ • w) = σ * cr e z₀ + (σ * σ) * (δ * (e 0 * e 0 + e 1 * e 1)) := by
    simp only [cr, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [this, c5, hσ2]
  have := mul_pos hδ hee
  linarith

/-! ### Infinite spirals -/

/-- A sequence in which each point is chosen from the three before it. -/
theorem exists_seq {A : ℕ → Plane → Plane → Plane → Prop}
    {Φ : ℕ → Plane → Plane → Plane → Plane → Prop}
    (step : ∀ h p q r, A h p q r → ∃ z, Φ h p q r z ∧ A (h + 1) q r z) {p q r : Plane}
    (h0 : A 0 p q r) : ∃ z : ℕ → Plane, z 0 = p ∧ z 1 = q ∧ z 2 = r ∧
      ∀ h, A h (z h) (z (h + 1)) (z (h + 2)) ∧ Φ h (z h) (z (h + 1)) (z (h + 2)) (z (h + 3)) := by
  classical
  choose! g hg using step
  let s : ℕ → Plane × Plane × Plane := fun h =>
    Nat.rec (p, q, r) (fun h s => (s.2.1, s.2.2, g h s.1 s.2.1 s.2.2)) h
  have hs : ∀ h, s (h + 1) = ((s h).2.1, (s h).2.2, g h (s h).1 (s h).2.1 (s h).2.2) := fun h => rfl
  have hA : ∀ h, A h (s h).1 (s h).2.1 (s h).2.2 := by
    intro h
    induction h with
    | zero => exact h0
    | succ h ih => rw [hs]; exact (hg h _ _ _ ih).2
  have e1 : ∀ h, (s (h + 1)).1 = (s h).2.1 := fun h => by rw [hs]
  have e2 : ∀ h, (s (h + 1)).2.1 = (s h).2.2 := fun h => by rw [hs]
  have e3 : ∀ h, (s (h + 3)).1 = g h (s h).1 (s h).2.1 (s h).2.2 := fun h => rfl
  have e4 : ∀ h, (s (h + 2)).1 = (s h).2.2 := fun h => rfl
  refine ⟨fun h => (s h).1, rfl, rfl, rfl, fun h => ?_⟩
  simp only [e1, e3, e4]
  have e5 : (s (h + 1)).2.1 = (s h).2.2 := e2 h
  exact ⟨by rw [e5]; exact hA h, by rw [e5]; exact (hg h _ _ _ (hA h)).1⟩

/-! ### Prescribed sides -/

/-- `z` lies strictly on the left of the line through `0` in the direction `e` if `b` is true, and
strictly on the right of it if `b` is false. -/
def OnSide (e : Plane) (b : Bool) (z : Plane) : Prop := 0 < (if b then 1 else -1) * cr e z

theorem onSide_true {e z : Plane} : OnSide e true z ↔ 0 < cr e z := by simp [OnSide]

theorem onSide_false {e z : Plane} : OnSide e false z ↔ cr e z < 0 := by simp [OnSide]

/-- **Spirals with prescribed sides.** Start with `q` and `r` on opposite sides. The side of each
new point can be prescribed provided no three consecutive points in the sequence beginning with
`q, r` lie on the same side. -/
theorem exists_sides {e p q r : Plane} (h : Good e p q r) {s : ℕ → Bool} (hq : OnSide e (s 1) q)
    (hr : OnSide e (s 2) r) (h12 : s 1 ≠ s 2)
    (hs : ∀ h, ¬ (s (h + 1) = s (h + 2) ∧ s (h + 2) = s (h + 3))) :
    ∃ z : ℕ → Plane, z 0 = p ∧ z 1 = q ∧ z 2 = r ∧ ∀ h, Good e (z h) (z (h + 1)) (z (h + 2)) ∧
      Inside (z h) (z (h + 1)) (z (h + 2)) (z (h + 3)) ∧ OnSide e (s (h + 1)) (z (h + 1)) := by
  let A : ℕ → Plane → Plane → Plane → Prop := fun h p q r => Good e p q r ∧
    OnSide e (s (h + 1)) q ∧ OnSide e (s (h + 2)) r ∧
      (s (h + 1) = s (h + 2) → OnSide e (!s (h + 2)) p)
  suffices step : ∀ h p q r, A h p q r → ∃ z, Inside p q r z ∧ A (h + 1) q r z by
    obtain ⟨z, z0, z1, z2, hz⟩ := exists_seq (Φ := fun _ p q r z => Inside p q r z) step
      (show A 0 p q r from ⟨h, hq, hr, fun h => absurd h h12⟩)
    exact ⟨z, z0, z1, z2, fun h => ⟨(hz h).1.1, (hz h).2, (hz h).1.2.1⟩⟩
  rintro h p q r ⟨hG, hq, hr, hp⟩
  change ∃ z, Inside p q r z ∧ Good e q r z ∧ OnSide e (s (h + 2)) r ∧ OnSide e (s (h + 3)) z ∧
    (s (h + 2) = s (h + 3) → OnSide e (!s (h + 3)) q)
  by_cases heq : s (h + 1) = s (h + 2)
  · -- the two newest corners are on the same side, and the oldest one is on the other side
    have h3 : s (h + 3) = !s (h + 2) := by
      have := hs h
      cases h1 : s (h + 2) <;> cases h2 : s (h + 3) <;> simp_all
    obtain ⟨z, hz1, hz2, t, ht, rfl⟩ := slow_step hG
    refine ⟨_, hz1, hz2, hr, ?_, fun h4 => by rw [h3] at h4; simp at h4⟩
    have h5 := hp heq
    rw [h3]
    have h6 : cr e (t • p) = t * cr e p := by
      simp only [cr, PiLp.smul_apply, smul_eq_mul]; ring
    unfold OnSide at h5 ⊢
    rw [h6, mul_left_comm]; exact mul_pos ht h5
  · -- they are on different sides
    have hq' : s (h + 1) = !s (h + 2) := by
      cases h1 : s (h + 1) <;> cases h2 : s (h + 2) <;> simp_all
    have sgn : ∀ b : Bool, ((if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1) := by
      intro b; cases b <;> simp
    have hq2 : (if s (h + 2) then 1 else -1 : ℝ) * cr e q < 0 := by
      rw [hq'] at hq
      unfold OnSide at hq
      cases h1 : s (h + 2) <;> simp [h1] at hq ⊢ <;> linarith
    obtain ⟨z, hz1, hz2, hz3⟩ := side_step (sgn (s (h + 2))) (sgn (s (h + 3))) hG hr hq2
    refine ⟨z, hz1, hz2, hr, hz3, fun h4 => ?_⟩
    rw [← h4, ← hq']; exact hq

/-! ### Angles -/

theorem cr_pos_angle {a b : Plane} (h : 0 < cr a b) : 0 < signedAngle a b ∧ signedAngle a b < π :=
  (angle_pos_iff a b).1 h

theorem Inside.cr_pos {p q r : Plane} (h : Inside p q r 0) :
    0 < cr p q ∧ 0 < cr q r ∧ 0 < cr r p := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [signedArea, cr, PiLp.zero_apply] at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For points `a` and `b` off the line through `0` and `e`, a counterclockwise turn from `a` to `b`
by less than half a turn is the signed angle from `e` to `b` minus the one from `e` to `a`, plus
`2π` if `a` is on the left side of this line and `b` on the right side. -/
theorem angle_step {e a b : Plane} {s t : Bool} (ha : OnSide e s a) (hb : OnSide e t b)
    (h : 0 < cr a b) : signedAngle a b = signedAngle e b - signedAngle e a +
      2 * π * (if s = true ∧ t = false then 1 else 0) := by
  have hπ := Real.pi_pos
  have a0 : a ≠ 0 := by rintro rfl; simp [cr] at h
  have b0 : b ≠ 0 := by rintro rfl; simp [cr] at h
  have e0 : e ≠ 0 := by rintro rfl; simp [OnSide, cr] at ha
  have h3 := cr_pos_angle h
  obtain ⟨n, hn⟩ := exists_int_of_exp (x := signedAngle a b - (signedAngle e b - signedAngle e a))
    (by
      push_cast
      rw [sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, exp_angle a0 b0, exp_angle e0 b0,
        exp_angle e0 a0]
      have := dirC_ne a0
      have := dirC_ne b0
      have := dirC_ne e0
      field_simp)
  have left : ∀ {v}, OnSide e true v → 0 < signedAngle e v ∧ signedAngle e v < π := fun hv =>
    cr_pos_angle (onSide_true.1 hv)
  have right : ∀ {v}, OnSide e false v → -π < signedAngle e v ∧ signedAngle e v < 0 := fun {v} hv =>
    ⟨(angle_mem e v).1, (angle_pos_iff e v).2 (onSide_false.1 hv)⟩
  have key : ∀ m : ℤ, -1 < (n - m : ℝ) → (n - m : ℝ) < 1 → n = m := by
    intro m h1 h2
    have h1 : -1 < n - m := by exact_mod_cast h1
    have h2 : n - m < 1 := by exact_mod_cast h2
    omega
  cases s <;> cases t
  · have h1 := right ha
    have h2 := right hb
    obtain rfl := key 0 (by push_cast; nlinarith) (by push_cast; nlinarith)
    simp at hn ⊢; linarith
  · have h1 := right ha
    have h2 := left hb
    obtain rfl := key 0 (by push_cast; nlinarith) (by push_cast; nlinarith)
    simp at hn ⊢; linarith
  · have h1 := left ha
    have h2 := right hb
    obtain rfl := key 1 (by push_cast; nlinarith) (by push_cast; nlinarith)
    simp at hn ⊢; linarith
  · have h1 := left ha
    have h2 := left hb
    obtain rfl := key 0 (by push_cast; nlinarith) (by push_cast; nlinarith)
    simp at hn ⊢; linarith

/-- The turn of the first `m` steps after the third point. -/
def turnSum (z : ℕ → Plane) (m : ℕ) : ℝ :=
  ∑ h ∈ Finset.range m, signedAngle (z (h + 2)) (z (h + 3))

/-! ### The spirals -/

/-- The sides for the spiral with `a` fast blocks. The points with the numbers `4 b + 3` to
`4 b + 6` form the block `b`. A fast block changes the side at every step. A slow block has the
sides right, left, left, right. Every block ends on the right. -/
def sides (a h : ℕ) : Bool :=
  if h % 4 = 1 then true else if h % 4 = 2 then false
  else if h % 4 = 3 then decide (h / 4 < a) else !decide (h / 4 ≤ a)

theorem sides_one (a b : ℕ) : sides a (4 * b + 1) = true := by
  simp [sides, show (4 * b + 1) % 4 = 1 by omega]

theorem sides_two (a b : ℕ) : sides a (4 * b + 2) = false := by
  simp [sides, show (4 * b + 2) % 4 = 2 by omega]

theorem sides_three (a b : ℕ) : sides a (4 * b + 3) = decide (b < a) := by
  simp [sides, show (4 * b + 3) % 4 = 3 by omega, show (4 * b + 3) / 4 = b by omega]

theorem sides_four (a b : ℕ) : sides a (4 * b + 4) = !decide (b < a) := by
  simp [sides, show (4 * b + 4) % 4 = 0 by omega, show (4 * b + 4) / 4 = b + 1 by omega]

theorem sides_ne (a h : ℕ) :
    ¬ (sides a (h + 1) = sides a (h + 2) ∧ sides a (h + 2) = sides a (h + 3)) := by
  obtain ⟨b, i, hi, rfl⟩ : ∃ b i, i < 4 ∧ h = 4 * b + i := ⟨h / 4, h % 4, by omega, by omega⟩
  have h5 : sides a (4 * b + 5) = true := sides_one a (b + 1)
  have h6 : sides a (4 * b + 6) = false := sides_two a (b + 1)
  interval_cases i
  · simp [sides_one, sides_two]
  · simp only [add_assoc, Nat.reduceAdd, sides_two, sides_three, sides_four]
    cases decide (b < a) <;> simp
  · simp only [add_assoc, Nat.reduceAdd, sides_three, sides_four]
    cases decide (b < a) <;> simp
  · simp only [add_assoc, Nat.reduceAdd, h5, h6]
    simp

/-- The turn of a spiral with `a` fast blocks after its first `m` blocks. -/
theorem sides_turn {e : Plane} {a : ℕ} {z : ℕ → Plane}
    (hz : ∀ h, Good e (z h) (z (h + 1)) (z (h + 2)) ∧ OnSide e (sides a (h + 1)) (z (h + 1)))
    (m : ℕ) : turnSum z (4 * m) = signedAngle e (z (4 * m + 2)) - signedAngle e (z 2) +
      2 * π * (m + min a m : ℕ) := by
  have step : ∀ h, signedAngle (z (h + 2)) (z (h + 3)) = signedAngle e (z (h + 3)) -
      signedAngle e (z (h + 2)) +
        2 * π * (if sides a (h + 2) = true ∧ sides a (h + 3) = false then 1 else 0) := fun h =>
    angle_step (hz (h + 1)).2 (hz (h + 2)).2 (hz (h + 1)).1.1.cr_pos.2.1
  induction m with
  | zero => simp [turnSum]
  | succ m ih =>
    have h4 : turnSum z (4 * (m + 1)) = turnSum z (4 * m) +
        signedAngle (z (4 * m + 2)) (z (4 * m + 3)) + signedAngle (z (4 * m + 3)) (z (4 * m + 4)) +
          signedAngle (z (4 * m + 4)) (z (4 * m + 5)) +
          signedAngle (z (4 * m + 5)) (z (4 * m + 6)) := by
      rw [turnSum, show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, turnSum]
    have k1 := step (4 * m)
    have k2 := step (4 * m + 1)
    have k3 := step (4 * m + 2)
    have k4 := step (4 * m + 3)
    have h5 : sides a (4 * m + 5) = true := sides_one a (m + 1)
    have h6 : sides a (4 * m + 6) = false := sides_two a (m + 1)
    simp only [add_assoc, Nat.reduceAdd, sides_two, sides_three, sides_four, h5, h6] at k1 k2 k3 k4
    rw [h4, ih, k1, k2, k3, k4, show 4 * (m + 1) + 2 = 4 * m + 6 by ring]
    by_cases hm : m < a
    · rw [min_eq_right hm.le, min_eq_right (Nat.succ_le_of_lt hm)]
      simp [hm]; ring
    · rw [min_eq_left (not_lt.1 hm), min_eq_left (by omega : a ≤ m + 1)]
      simp [hm]; ring

/-- **The spirals.** For each `N` there are `N` spirals with the same number `4 (N - 1)` of steps
that start at the same triangle. With the last turn to the direction `e`, the spiral number `a`
turns by `N - 1 + a` full turns and an angle that is the same for all of them. -/
theorem exists_spirals {e p q r : Plane} (hG : Good e p q r) (hr : cr e r < 0) (hq : 0 < cr e q)
    (N : ℕ) : ∃ Z : ℕ → ℕ → Plane, ∀ a < N, (Z a 0 = p ∧ Z a 1 = q ∧ Z a 2 = r) ∧
      (∀ h, Inside (Z a h) (Z a (h + 1)) (Z a (h + 2)) (Z a (h + 3))) ∧
      (Inside (Z a (4 * (N - 1))) (Z a (4 * (N - 1) + 1)) (Z a (4 * (N - 1) + 2)) e ∧
        Inside (Z a (4 * (N - 1) + 1)) (Z a (4 * (N - 1) + 2)) e 0) ∧
      turnSum (Z a) (4 * (N - 1)) + signedAngle (Z a (4 * (N - 1) + 2)) e =
        2 * π * (N - 1 + a : ℕ) - signedAngle e r := by
  choose Z z0 z1 z2 hZ using fun a : ℕ => exists_sides (s := sides a) hG
    (by rw [show sides a 1 = true from sides_one a 0]; exact onSide_true.2 hq)
    (by rw [show sides a 2 = false from sides_two a 0]; exact onSide_false.2 hr)
    (by rw [show sides a 1 = true from sides_one a 0, show sides a 2 = false from sides_two a 0]
        decide) (sides_ne a)
  refine ⟨Z, fun a ha => ⟨⟨z0 a, z1 a, z2 a⟩, fun h => (hZ a h).2.1, ?_, ?_⟩⟩
  · have hG' := (hZ a (4 * (N - 1))).1
    have h1 := (hZ a (4 * (N - 1))).2.2
    have h2 := (hZ a (4 * (N - 1) + 1)).2.2
    rw [sides_one, onSide_true] at h1
    rw [show 4 * (N - 1) + 1 + 1 = 4 * (N - 1) + 2 from rfl, sides_two, onSide_false] at h2
    refine ⟨hG'.2, ?_, ?_, ?_⟩
    · have : signedArea 0 (Z a (4 * (N - 1) + 2)) e = -cr e (Z a (4 * (N - 1) + 2)) := by
        simp only [signedArea, cr, PiLp.zero_apply]; ring
      rw [this]; linarith
    · have : signedArea (Z a (4 * (N - 1) + 1)) 0 e = cr e (Z a (4 * (N - 1) + 1)) := by
        simp only [signedArea, cr, PiLp.zero_apply]; ring
      rw [this]; exact h1
    · rw [← signedArea_rot]; exact hG'.1.1
  · have h1 := sides_turn (fun h => ⟨(hZ a h).1, (hZ a h).2.2⟩) (N - 1)
    have h2 := (hZ a (4 * (N - 1) + 1)).2.2
    rw [show 4 * (N - 1) + 1 + 1 = 4 * (N - 1) + 2 from rfl, sides_two, onSide_false] at h2
    -- the last turn undoes the angle of the newest corner
    have h3 := (angle_pos_iff e _).2 h2
    have h4 := cang_symm e (Z a (4 * (N - 1) + 2))
    have h5 : 0 < cr (Z a (4 * (N - 1) + 2)) e := by
      have : cr (Z a (4 * (N - 1) + 2)) e = -cr e (Z a (4 * (N - 1) + 2)) := by
        simp only [cr]; ring
      rw [this]; linarith
    rw [(cang_of_pos h5).1, cang_of_ne (by linarith [Real.pi_pos])] at h4
    rw [h1, h4, z2, min_eq_left (by omega : a ≤ N - 1)]
    ring

end LinearConstraintsConnectedFibresAllDrawings
