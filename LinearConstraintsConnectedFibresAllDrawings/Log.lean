/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.Homotopy.Lifting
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
# Continuous logarithms of maps without zeros

The increment of a continuous logarithm along a path, its continuous dependence on parameters, the
gluing of logarithms, and the fact that there is no logarithm on a circle around the origin. These
replace the homology arguments of the written proof about abstract disks.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

/-- Two continuous logarithms of one function on a preconnected space differ by a constant. -/
theorem log_unique {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {g g' : Z → ℂ}
    (hg : Continuous g) (hg' : Continuous g') (h : ∀ z, Complex.exp (g z) = Complex.exp (g' z))
    (a b : Z) : g a - g' a = g b - g' b := by
  have key : g = fun z => g' z + (g a - g' a) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq hg (hg'.add continuous_const) ?_ a (by simp)
    funext z
    apply Subtype.ext
    simp only [Function.comp]
    rw [Complex.exp_add, Complex.exp_sub, h a, div_self (Complex.exp_ne_zero _), mul_one, h z]
  have := congrFun key b
  rw [this]; ring

/-- Two continuous logarithms of one function on a preconnected set differ by a constant. -/
theorem log_unique_on {Z : Type*} [TopologicalSpace Z] {A : Set Z} (hA : IsPreconnected A)
    {g g' : Z → ℂ} (hg : ContinuousOn g A) (hg' : ContinuousOn g' A)
    (h : ∀ z ∈ A, Complex.exp (g z) = Complex.exp (g' z)) {a b : Z} (ha : a ∈ A) (hb : b ∈ A) :
    g a - g' a = g b - g' b := by
  have := isPreconnected_iff_preconnectedSpace.1 hA
  exact log_unique (Z := A) hg.domRestrict hg'.domRestrict (fun z => h z z.2) ⟨a, ha⟩ ⟨b, hb⟩

/-- A path without zeros has a continuous logarithm. -/
theorem exists_log_path {f : unitInterval → ℂ} (hf : Continuous f) (h0 : ∀ s, f s ≠ 0) :
    ∃ g : unitInterval → ℂ, Continuous g ∧ ∀ s, Complex.exp (g s) = f s := by
  obtain ⟨G, hG, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    ⟨fun s => (⟨f s, h0 s⟩ : {z : ℂ // z ≠ 0}), hf.subtype_mk h0⟩ (Complex.log (f 0))
    (Subtype.ext (Complex.exp_log (h0 0)).symm)
  exact ⟨G, G.continuous, fun s => congrArg Subtype.val (congrFun hG s)⟩

open Classical in
/-- The increment of a continuous logarithm of `f` along the unit interval. -/
def logIncr (f : unitInterval → ℂ) : ℂ :=
  if h : ∃ g : unitInterval → ℂ, Continuous g ∧ ∀ s, Complex.exp (g s) = f s then
    h.choose 1 - h.choose 0 else 0

theorem logIncr_eq {f g : unitInterval → ℂ} (hg : Continuous g)
    (h : ∀ s, Complex.exp (g s) = f s) : logIncr f = g 1 - g 0 := by
  have hex : ∃ g : unitInterval → ℂ, Continuous g ∧ ∀ s, Complex.exp (g s) = f s := ⟨g, hg, h⟩
  rw [logIncr, dite_eq_left hex]
  have := log_unique hex.choose_spec.1 hg
    (fun s => (hex.choose_spec.2 s).trans (h s).symm) 1 0
  linear_combination this

theorem exp_logIncr {f : unitInterval → ℂ} (hf : Continuous f) (h0 : ∀ s, f s ≠ 0) :
    Complex.exp (logIncr f) = f 1 / f 0 := by
  obtain ⟨g, hg, h⟩ := exists_log_path hf h0
  rw [logIncr_eq hg h, Complex.exp_sub, h, h]

/-- The increment depends continuously on parameters. -/
theorem continuous_logIncr {Y : Type*} [TopologicalSpace Y] {F : Y × unitInterval → ℂ}
    (hF : Continuous F) (h0 : ∀ p, F p ≠ 0) : Continuous fun y => logIncr fun s => F (y, s) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨g, hg, hgF⟩ := exists_log_path (f := fun s => F (y₀, s))
    (hF.comp (by fun_prop)) (fun s => h0 _)
  have hR : Continuous fun p : Y × unitInterval => F p / F (y₀, p.2) :=
    hF.div (hF.comp (by fun_prop)) fun p => h0 _
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ s : unitInterval, s ∈ (univ : Set unitInterval) →
      F (y, s) / F (y₀, s) ∈ Metric.ball (1 : ℂ) 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hR.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ?_)
    simp [div_self (h0 (y₀, s))]
  have hsl : ∀ z ∈ Metric.ball (1 : ℂ) 1, z ∈ Complex.slitPlane := fun z hz =>
    Complex.ball_one_subset_slitPlane hz
  have heq : ∀ᶠ y in 𝓝 y₀, logIncr (fun s => F (y, s)) =
      (g 1 + Complex.log (F (y, 1) / F (y₀, 1))) - (g 0 + Complex.log (F (y, 0) / F (y₀, 0))) := by
    filter_upwards [hev] with y hy
    refine logIncr_eq (g := fun s => g s + Complex.log (F (y, s) / F (y₀, s))) ?_ ?_
    · refine hg.add (Continuous.clog ?_ fun s => hsl _ (hy s (mem_univ s)))
      exact hR.comp (Continuous.prodMk_right y)
    · intro s
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero (h0 _) (h0 _)), hgF,
        mul_div_cancel₀ _ (h0 _)]
  refine ContinuousAt.congr ?_ (heq.mono fun _ h => h.symm)
  have hc : ∀ s : unitInterval, ContinuousAt (fun y => Complex.log (F (y, s) / F (y₀, s))) y₀ := by
    intro s
    refine ContinuousAt.clog (hR.comp (Continuous.prodMk_left s)).continuousAt ?_
    simp [div_self (h0 (y₀, s))]
  exact (continuousAt_const.add (hc 1)).sub (continuousAt_const.add (hc 0))

/-- On a space contracted to a point, every continuous function without zeros has a continuous
logarithm. -/
theorem exists_log_of_contraction {Z : Type*} [TopologicalSpace Z] {F : Z → ℂ}
    (hF : Continuous F) (h0 : ∀ z, F z ≠ 0) (z₀ : Z) (H : Z × unitInterval → Z)
    (hH : Continuous H) (hH0 : ∀ z, H (z, 0) = z₀) (hH1 : ∀ z, H (z, 1) = z) :
    ∃ g : Z → ℂ, Continuous g ∧ ∀ z, Complex.exp (g z) = F z := by
  refine ⟨fun z => Complex.log (F z₀) + logIncr fun s => F (H (z, s)),
    continuous_const.add (continuous_logIncr (hF.comp hH) fun p => h0 _), fun z => ?_⟩
  rw [Complex.exp_add, exp_logIncr (f := fun s => F (H (z, s)))
    (hF.comp (hH.comp (by fun_prop))) (fun s => h0 _),
    Complex.exp_log (h0 _), hH0, hH1, mul_div_cancel₀ _ (h0 _)]

/-- `g` is a continuous logarithm of `F` on `A`. -/
def IsLogOn {Z : Type*} [TopologicalSpace Z] (g F : Z → ℂ) (A : Set Z) : Prop :=
  ContinuousOn g A ∧ ∀ z ∈ A, Complex.exp (g z) = F z

theorem exists_isLogOn_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {A : Set E} {c : E} (hA : StarConvex ℝ c A)
    (hc : c ∈ A) {F : E → ℂ} (hF : ContinuousOn F A) (h0 : ∀ z ∈ A, F z ≠ 0) :
    ∃ g, IsLogOn g F A := by
  classical
  have hmem : ∀ p : A × unitInterval, c + (p.2 : ℝ) • ((p.1 : E) - c) ∈ A := by
    rintro ⟨z, s⟩
    have := hA z.2 (a := 1 - (s : ℝ)) (b := s) (by linarith [s.2.2]) s.2.1 (by ring)
    convert this using 1
    simp only [smul_sub, sub_smul, one_smul]; abel
  obtain ⟨g, hg, h⟩ := exists_log_of_contraction (Z := A) hF.domRestrict (fun z => h0 z z.2) ⟨c, hc⟩
    (fun p => ⟨c + (p.2 : ℝ) • ((p.1 : E) - c), hmem p⟩) (by fun_prop)
    (fun z => by simp) (fun z => by simp)
  refine ⟨fun z => if hz : z ∈ A then g ⟨z, hz⟩ else 0, ?_, fun z hz => by simp [hz, h ⟨z, hz⟩]⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert hg using 1
  funext z
  simp

/-- Gluing of logarithms on finitely many relatively closed pieces. -/
theorem exists_isLogOn_glue {Z ι : Type*} [TopologicalSpace Z] [Finite ι] {A : Set Z}
    {E : ι → Set Z} (hE : ∀ i, IsClosed (E i)) (hA : A ⊆ ⋃ i, E i) {F : Z → ℂ} {g : ι → Z → ℂ}
    (hg : ∀ i, IsLogOn (g i) F (A ∩ E i))
    (hc : ∀ i j, ∀ z ∈ A, z ∈ E i → z ∈ E j → g i z = g j z) : ∃ g, IsLogOn g F A := by
  classical
  have hex : ∀ z : A, ∃ i, z.1 ∈ E i := fun z => by simpa using hA z.2
  choose i hi using hex
  let G : Z → ℂ := fun z => if hz : z ∈ A then g (i ⟨z, hz⟩) z else 0
  have hG : ∀ j, ∀ z ∈ A, z ∈ E j → G z = g j z := by
    intro j z hz hj
    simp only [G, dite_eq_left hz]
    exact hc _ _ z hz (hi ⟨z, hz⟩) hj
  refine ⟨G, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hlf : LocallyFinite fun j => ((↑) : A → Z) ⁻¹' E j := locallyFinite_of_finite _
    refine hlf.continuous (by ext z; simpa using hA z.2)
      (fun j => (hE j).preimage continuous_subtype_val) fun j => ?_
    have h1 : ContinuousOn (fun z : A => g j z) (((↑) : A → Z) ⁻¹' E j) :=
      (hg j).1.comp continuous_subtype_val.continuousOn fun z hz => ⟨z.2, hz⟩
    exact h1.congr fun z hz => hG j z z.2 hz
  · rw [hG _ z hz (hi ⟨z, hz⟩)]
    exact (hg _).2 z ⟨hz, hi ⟨z, hz⟩⟩

/-- There is no periodic continuous logarithm on a circle around the origin. -/
theorem no_log_circle {r : ℝ} {G : ℝ → ℂ} (hG : Continuous G)
    (h : ∀ s, Complex.exp (G s) = r * Complex.exp (s * Complex.I)) (hr : 0 < r) :
    G (2 * Real.pi) ≠ G 0 := by
  intro hper
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have := log_unique hG (g' := fun s : ℝ => Complex.log r + s * Complex.I) (by fun_prop)
    (fun s => by rw [h, Complex.exp_add, Complex.exp_log hr']) (2 * Real.pi) 0
  rw [hper] at this
  have h2 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by
    simp only [Complex.ofReal_zero, zero_mul] at this
    linear_combination -this
  simp [Real.pi_ne_zero] at h2

end LinearConstraintsConnectedFibresAllDrawings
