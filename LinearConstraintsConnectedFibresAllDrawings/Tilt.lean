/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Polygon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Continuous minimizers of convex functions

Let `G` be a jointly continuous family of functions on the plane, each of which tends to infinity
at infinity. Suppose that for each parameter a continuous vector field `g` satisfies the strict
gradient inequality for `G`. Then for each parameter `g` has a unique zero, which depends
continuously on the parameter. This is applied to logarithms of sums of exponentials.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

/-- The critical points of a family of strictly convex coercive functions depend continuously on
the parameter. The convexity is given by the gradient inequality. -/
theorem exists_continuous_critical {Z : Type*} [TopologicalSpace Z] {G : Z → Plane → ℝ}
    {g : Z → Plane → Plane} (hG : Continuous fun p : Z × Plane => G p.1 p.2)
    (hg : ∀ z, Continuous (g z))
    (hgrad : ∀ z w w', w' ≠ w → G z w + inner ℝ (g z w) (w' - w) < G z w')
    (hco : ∀ z, Tendsto (G z) (cocompact Plane) atTop) :
    ∃ W : Z → Plane, Continuous W ∧ (∀ z, g z (W z) = 0) ∧ ∀ z w, g z w = 0 → w = W z := by
  have hGz : ∀ z, Continuous (G z) := fun z => hG.comp (Continuous.prodMk_right z)
  have hmin : ∀ z, ∃ w, ∀ w', G z w ≤ G z w' := fun z => (hGz z).exists_forall_le (hco z)
  choose W hW using hmin
  -- strict minimality
  have hcrit : ∀ z, g z (W z) = 0 := by
    intro z
    by_contra h0
    set v := g z (W z)
    have hc : Continuous fun ε : ℝ => inner ℝ (g z (W z - ε • v)) v :=
      ((hg z).comp (by fun_prop)).inner continuous_const
    have hpos : 0 < inner ℝ (g z (W z - (0 : ℝ) • v)) v := by
      rw [zero_smul, sub_zero]; exact real_inner_self_pos.2 h0
    have hev := (hc.tendsto 0).eventually (lt_mem_nhds hpos)
    obtain ⟨ε, h1, h2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
    have h2 : 0 < ε := h2
    have hne : W z ≠ W z - ε • v := fun h => by
      have : ε • v = 0 := by simpa using h.symm
      exact (smul_ne_zero h2.ne' h0) this
    have h3 := hgrad z (W z - ε • v) (W z) hne
    rw [show W z - (W z - ε • v) = ε • v by abel, inner_smul_right] at h3
    have := hW z (W z - ε • v)
    have := mul_pos h2 h1
    linarith
  have huniq : ∀ z w, w ≠ W z → G z (W z) < G z w := by
    intro z w hw
    have := hgrad z (W z) w hw
    rwa [hcrit z, inner_zero_left, add_zero] at this
  refine ⟨W, continuous_iff_continuousAt.2 fun z₀ => ?_, hcrit, fun z w hw => ?_⟩
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hK : IsCompact (Metric.sphere (W z₀) (ε / 2)) := isCompact_sphere _ _
    have hev : ∀ᶠ z in 𝓝 z₀, ∀ w ∈ Metric.sphere (W z₀) (ε / 2), 0 < G z w - G z (W z₀) := by
      refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
      have hc : Continuous fun p : Z × Plane => G p.1 p.2 - G p.1 (W z₀) :=
        hG.sub (hG.comp (continuous_fst.prodMk continuous_const))
      refine hc.continuousAt.eventually (lt_mem_nhds ?_)
      have : w ≠ W z₀ := by
        rintro rfl
        rw [mem_sphere_iff_norm, sub_self, norm_zero] at hw
        linarith
      exact sub_pos.2 (huniq z₀ w this)
    filter_upwards [hev] with z hz
    by_contra hfar
    push Not at hfar
    -- the segment to the minimizer crosses the sphere
    set v := W z - W z₀ with hv
    have hd : dist (W z) (W z₀) = ‖v‖ := dist_eq_norm _ _
    rw [hd] at hfar
    have hvpos : 0 < ‖v‖ := by linarith
    set s := ε / 2 / ‖v‖ with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by rw [hs, div_lt_one hvpos]; linarith
    have hw : W z₀ + s • v ∈ Metric.sphere (W z₀) (ε / 2) := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
        hs, div_mul_cancel₀ _ hvpos.ne']
    have h1 := hz _ hw
    have hv0 : v ≠ 0 := norm_pos_iff.1 hvpos
    have n1 : W z₀ ≠ W z₀ + s • v := fun h => smul_ne_zero hs0.ne' hv0 (by simpa using h.symm)
    have n2 : W z ≠ W z₀ + s • v := fun h => by
      have : (1 - s) • v = 0 := by
        rw [sub_smul, one_smul, hv, sub_eq_zero, sub_eq_iff_eq_add']; exact h
      exact smul_ne_zero (by linarith) hv0 this
    have g1 := hgrad z _ _ n1
    have g2 := hgrad z _ _ n2
    rw [show W z₀ - (W z₀ + s • v) = -(s • v) by abel, inner_neg_right, inner_smul_right] at g1
    rw [show W z - (W z₀ + s • v) = (1 - s) • v by rw [hv]; module, inner_smul_right] at g2
    have h3 := hW z (W z₀)
    have hA : (1 - s) * G z (W z₀) + s * G z (W z) ≤ G z (W z₀) := by nlinarith
    nlinarith
  · by_contra hne
    have h1 := hgrad z w (W z) (Ne.symm hne)
    rw [hw, inner_zero_left, add_zero] at h1
    exact absurd (hW z w) (not_le.2 h1)

section LogSum

variable {ι : Type*} [Fintype ι]

/-- The sum of exponentials `∑ h_b exp ⟨w, y_b⟩`. -/
def expSum (h : ι → ℝ) (y : ι → Plane) (w : Plane) : ℝ := ∑ b, h b * Real.exp (inner ℝ w (y b))

/-- The mean of the points `y_b` with weights proportional to `h_b exp ⟨w, y_b⟩`. -/
def expMean (h : ι → ℝ) (y : ι → Plane) (w : Plane) : Plane :=
  (expSum h y w)⁻¹ • ∑ b, (h b * Real.exp (inner ℝ w (y b))) • y b

variable [Nonempty ι]

theorem expSum_pos {h : ι → ℝ} (h0 : ∀ b, 0 < h b) (y : ι → Plane) (w : Plane) :
    0 < expSum h y w :=
  Finset.sum_pos (fun b _ => mul_pos (h0 b) (Real.exp_pos _)) Finset.univ_nonempty

theorem log_expSum_gradient {h : ι → ℝ} (h0 : ∀ b, 0 < h b) (y : ι → Plane) (w w' : Plane) :
    Real.log (expSum h y w) + inner ℝ (expMean h y w) (w' - w) ≤ Real.log (expSum h y w') ∧
      ((∃ b, inner ℝ (y b) (w' - w) ≠ inner ℝ (expMean h y w) (w' - w)) →
        Real.log (expSum h y w) + inner ℝ (expMean h y w) (w' - w) < Real.log (expSum h y w')) := by
  have hZ := expSum_pos h0 y w
  have hZ' := expSum_pos h0 y w'
  set v := w' - w with hv
  set μ := inner ℝ (expMean h y w) v with hμ
  have hmean : ∑ b, h b * Real.exp (inner ℝ w (y b)) * (inner ℝ (y b) v - μ) = 0 := by
    have : ∑ b, h b * Real.exp (inner ℝ w (y b)) * inner ℝ (y b) v = expSum h y w * μ := by
      rw [hμ, expMean, real_inner_smul_left, sum_inner, mul_inv_cancel_left₀ hZ.ne']
      simp only [real_inner_smul_left]
    simp only [mul_sub, Finset.sum_sub_distrib, this, ← Finset.sum_mul]
    rw [← expSum]; ring
  have hterm : ∀ b, h b * Real.exp (inner ℝ w' (y b)) =
      Real.exp μ * (h b * Real.exp (inner ℝ w (y b)) * Real.exp (inner ℝ (y b) v - μ)) := by
    intro b
    have : inner ℝ w' (y b) = μ + (inner ℝ w (y b) + (inner ℝ (y b) v - μ)) := by
      rw [hv, inner_sub_right, real_inner_comm w' (y b), real_inner_comm w (y b)]; ring
    rw [this, Real.exp_add, Real.exp_add]; ring
  have hge : ∀ b, h b * Real.exp (inner ℝ w (y b)) * (inner ℝ (y b) v - μ + 1) ≤
      h b * Real.exp (inner ℝ w (y b)) * Real.exp (inner ℝ (y b) v - μ) := fun b =>
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_pos (h0 b) (Real.exp_pos _)).le
  have hs : ∑ b, h b * Real.exp (inner ℝ w (y b)) * (inner ℝ (y b) v - μ + 1) = expSum h y w := by
    simp only [mul_add, Finset.sum_add_distrib, hmean, mul_one, zero_add]; rfl
  have hs' : expSum h y w' = Real.exp μ *
      ∑ b, h b * Real.exp (inner ℝ w (y b)) * Real.exp (inner ℝ (y b) v - μ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => hterm b
  have hlog : ∀ S : ℝ, 0 < S → Real.log (Real.exp μ * S) = Real.log S + μ := fun S hS => by
    rw [Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp]; ring
  constructor
  · rw [hs', ← hlog _ hZ]
    refine Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← hs]; exact Finset.sum_le_sum fun b _ => hge b
  · rintro ⟨b, hb⟩
    rw [hs', ← hlog _ hZ]
    refine Real.log_lt_log (by positivity) (mul_lt_mul_of_pos_left ?_ (Real.exp_pos _))
    rw [← hs]
    refine Finset.sum_lt_sum (fun b _ => hge b) ⟨b, Finset.mem_univ _, ?_⟩
    exact mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.2 hb))
      (mul_pos (h0 b) (Real.exp_pos _))

/-- The logarithm of the sum of exponentials grows at least linearly when every open half-plane
through the origin contains one of the points. -/
theorem log_expSum_growth {h : ι → ℝ} (h0 : ∀ b, 0 < h b) {y : ι → Plane}
    (hy : ∀ w : Plane, w ≠ 0 → ∃ b, 0 < inner ℝ w (y b)) :
    ∃ ρ > 0, ∃ C : ℝ, ∀ w, ρ * ‖w‖ + C ≤ Real.log (expSum h y w) := by
  classical
  -- the largest value on the unit circle has a positive minimum
  let M : Plane → ℝ := fun w => Finset.univ.sup' Finset.univ_nonempty fun b => inner ℝ w (y b)
  have hM : Continuous M := Continuous.finset_sup'_apply Finset.univ_nonempty fun b _ => by fun_prop
  have hne : (Metric.sphere (0 : Plane) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn hne hM.continuousOn
  have hρ : 0 < M w₀ := by
    obtain ⟨b, hb⟩ := hy w₀ (by
      rintro rfl
      simp at hw₀)
    exact hb.trans_le (Finset.le_sup' (fun b => inner ℝ w₀ (y b)) (Finset.mem_univ b))
  obtain ⟨b₀, -, hb₀⟩ := Finset.univ.exists_min_image (fun b => Real.log (h b)) Finset.univ_nonempty
  refine ⟨M w₀, hρ, Real.log (h b₀), fun w => ?_⟩
  -- the bound along the best point
  obtain ⟨b, hb⟩ : ∃ b, M w₀ * ‖w‖ ≤ inner ℝ w (y b) := by
    by_cases hw : w = 0
    · exact ⟨b₀, by simp [hw]⟩
    have hn := norm_pos_iff.2 hw
    have h1 : M w₀ ≤ M (‖w‖⁻¹ • w) := hmin (by simp [norm_smul, hn.ne'])
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset ι))
      Finset.univ_nonempty fun b => inner ℝ (‖w‖⁻¹ • w) (y b)
    refine ⟨b, ?_⟩
    have h2 : M w₀ ≤ ‖w‖⁻¹ * inner ℝ w (y b) := by
      rw [← real_inner_smul_left, ← hb]; exact h1
    rw [← div_eq_inv_mul, le_div_iff₀ hn] at h2
    exact h2
  have h3 : h b * Real.exp (inner ℝ w (y b)) ≤ expSum h y w :=
    Finset.single_le_sum (f := fun b => h b * Real.exp (inner ℝ w (y b)))
      (fun b _ => (mul_pos (h0 b) (Real.exp_pos _)).le) (Finset.mem_univ b)
  have h4 := Real.log_le_log (mul_pos (h0 b) (Real.exp_pos _)) h3
  rw [Real.log_mul (h0 b).ne' (Real.exp_pos _).ne', Real.log_exp] at h4
  linarith [hb₀ b (Finset.mem_univ b)]

theorem continuous_expSum {Z : Type*} [TopologicalSpace Z] {h : Z → ι → ℝ} {y : Z → ι → Plane}
    (hh : Continuous h) (hy : Continuous y) :
    Continuous fun p : Z × Plane => expSum (h p.1) (y p.1) p.2 := by
  have h1 : ∀ b, Continuous fun z => h z b := fun b => (continuous_apply b).comp hh
  have h2 : ∀ b, Continuous fun z => y z b := fun b => (continuous_apply b).comp hy
  refine continuous_finsetSum _ fun b _ => ((h1 b).comp continuous_fst).mul ?_
  exact Real.continuous_exp.comp (continuous_snd.inner ((h2 b).comp continuous_fst))

theorem continuous_expMean {h : ι → ℝ} (h0 : ∀ b, 0 < h b) (y : ι → Plane) :
    Continuous (expMean h y) := by
  have h1 : Continuous (expSum h y) :=
    continuous_finsetSum _ fun b _ => continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.inner continuous_const))
  refine (h1.inv₀ fun w => (expSum_pos h0 y w).ne').smul (continuous_finsetSum _ fun b _ => ?_)
  exact (continuous_const.mul
    (Real.continuous_exp.comp (continuous_id.inner continuous_const))).smul continuous_const

/-- Continuous exponential tilting: there is a unique vector for which the weighted sum of the
tilted means is zero, and it depends continuously on the data. -/
theorem exists_tilt {Z κ : Type*} [TopologicalSpace Z] [Fintype κ] {m : κ → ℝ} (hm : ∀ l, 0 ≤ m l)
    (hm1 : ∑ l, m l = 1) {h : κ → Z → ι → ℝ} {y : Z → ι → Plane} (hh : ∀ l, Continuous (h l))
    (h0 : ∀ l z b, 0 < h l z b) (hy : Continuous y)
    (hyw : ∀ z (w : Plane), w ≠ 0 → ∃ b, 0 < inner ℝ w (y z b)) :
    ∃ W : Z → Plane, Continuous W ∧ (∀ z, ∑ l, m l • expMean (h l z) (y z) (W z) = 0) ∧
      ∀ z w, ∑ l, m l • expMean (h l z) (y z) w = 0 → w = W z := by
  obtain ⟨l₀, hl₀⟩ : ∃ l, 0 < m l := by
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos fun l (_ : l ∈ Finset.univ) => hno l
    rw [hm1] at this
    linarith
  refine exists_continuous_critical
    (G := fun z w => ∑ l, m l * Real.log (expSum (h l z) (y z) w))
    (g := fun z w => ∑ l, m l • expMean (h l z) (y z) w) ?_ ?_ ?_ ?_
  · refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
    exact (continuous_expSum (hh l) hy).log fun p => (expSum_pos (h0 l p.1) _ _).ne'
  · refine fun z => continuous_finsetSum _ fun l _ => ?_
    exact Continuous.smul (f := fun _ => m l) continuous_const (continuous_expMean (h0 l z) (y z))
  · intro z w w' hne
    have hv : w' - w ≠ 0 := sub_ne_zero.2 hne
    simp only [sum_inner, real_inner_smul_left]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, ?_⟩
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (log_expSum_gradient (h0 l z) (y z) w w').1 (hm l)
    · rw [← mul_add]
      refine mul_lt_mul_of_pos_left ((log_expSum_gradient (h0 l₀ z) (y z) w w').2 ?_) hl₀
      by_contra hno
      push Not at hno
      obtain ⟨b, hb⟩ := hyw z _ hv
      obtain ⟨b', hb'⟩ := hyw z _ (neg_ne_zero.2 hv)
      rw [inner_neg_left] at hb'
      have h1 := hno b
      have h2 := hno b'
      rw [real_inner_comm] at h1 h2
      linarith
  · intro z
    have hg : ∀ l, ∃ ρ > 0, ∃ C : ℝ, ∀ w, ρ * ‖w‖ + C ≤ Real.log (expSum (h l z) (y z) w) :=
      fun l => log_expSum_growth (h0 l z) (hyw z)
    choose ρ hρ C hC using hg
    have hpos : 0 < ∑ l, m l * ρ l :=
      Finset.sum_pos' (fun l _ => mul_nonneg (hm l) (hρ l).le) ⟨l₀, Finset.mem_univ _,
        mul_pos hl₀ (hρ l₀)⟩
    refine tendsto_atTop_mono
      (f := fun w => (∑ l, m l * ρ l) * ‖w‖ + ∑ l, m l * C l) (fun w => ?_) ?_
    · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      have := mul_le_mul_of_nonneg_left (hC l w) (hm l)
      linarith
    · exact tendsto_atTop_add_const_right _ _ ((tendsto_norm_cocompact_atTop).const_mul_atTop hpos)

/-- Continuous positive weights with mean zero. -/
theorem exists_weights_zero {Z : Type*} [TopologicalSpace Z] {y : Z → ι → Plane}
    (hy : Continuous y) (hyw : ∀ z (w : Plane), w ≠ 0 → ∃ b, 0 < inner ℝ w (y z b)) :
    ∃ r : Z → ι → ℝ, Continuous r ∧ (∀ z b, 0 < r z b) ∧ (∀ z, ∑ b, r z b = 1) ∧
      ∀ z, ∑ b, r z b • y z b = 0 := by
  obtain ⟨W, hW, hW0, -⟩ := exists_tilt (Z := Z) (κ := Unit) (m := fun _ => 1)
    (fun _ => zero_le_one) (by simp) (h := fun _ _ (_ : ι) => 1) (y := y)
    (fun _ => continuous_const) (fun _ _ _ => one_pos) hy hyw
  let S : Z → ℝ := fun z => expSum (fun _ : ι => 1) (y z) (W z)
  have hS : ∀ z, 0 < S z := fun z => expSum_pos (fun _ => one_pos) _ _
  have hSc : Continuous S :=
    (continuous_expSum (h := fun (_ : Z) (_ : ι) => (1 : ℝ)) continuous_const hy).comp
      (continuous_id.prodMk hW)
  refine ⟨fun z b => Real.exp (inner ℝ (W z) (y z b)) / S z, ?_, fun z b => ?_, fun z => ?_,
    fun z => ?_⟩
  · refine continuous_pi fun b => Continuous.div ?_ hSc fun z => (hS z).ne'
    exact Real.continuous_exp.comp (hW.inner ((continuous_apply b).comp hy))
  · exact div_pos (Real.exp_pos _) (hS z)
  · rw [← Finset.sum_div, div_eq_one_iff_eq (hS z).ne']
    simp only [S, expSum, one_mul]
  · have h1 := hW0 z
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, expMean, one_mul] at h1
    rw [← h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [S, smul_smul, div_eq_inv_mul]

end LogSum

end LinearConstraintsConnectedFibresAllDrawings
