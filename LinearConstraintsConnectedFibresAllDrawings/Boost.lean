/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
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
# Moving weighted means by changing boundary weights

Real-variable lemmas for retargeting. Adding mass at one point moves weighted means monotonically
towards that point, and adding mass at two corners of the unit square raises the first coordinate
and keeps the second one. The amounts depend continuously on the data, and are zero when nothing
has to move.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

/-- If `F` is jointly continuous, each `F z` is strictly increasing, and `c` is continuous with
`c z` in the range of `F z`, then the solution `s` of `F z s = c z` depends continuously on `z`. -/
theorem exists_continuous_inverse {Z : Type*} [TopologicalSpace Z] {F : Z → ℝ → ℝ}
    (hF : Continuous fun p : Z × ℝ => F p.1 p.2) (hm : ∀ z, StrictMono (F z)) {c : Z → ℝ}
    (hc : Continuous c) (hex : ∀ z, ∃ s, F z s = c z) :
    ∃ s : Z → ℝ, Continuous s ∧ ∀ z, F z (s z) = c z := by
  choose s hs using hex
  refine ⟨s, continuous_iff_continuousAt.2 fun z₀ => ?_, hs⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hF' : ∀ r, Continuous fun z => F z r := fun r => hF.comp (Continuous.prodMk_left r)
  have h1 : F z₀ (s z₀ - ε) < c z₀ := by rw [← hs z₀]; exact hm z₀ (by linarith)
  have h2 : c z₀ < F z₀ (s z₀ + ε) := by rw [← hs z₀]; exact hm z₀ (by linarith)
  filter_upwards [(hF' _).continuousAt.eventually_lt hc.continuousAt h1,
    hc.continuousAt.eventually_lt (hF' _).continuousAt h2] with z h3 h4
  rw [← hs z] at h3 h4
  have h3 := (hm z).lt_iff_lt.1 h3
  have h4 := (hm z).lt_iff_lt.1 h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The same on the half-line: `F z` is strictly increasing for `s ≥ 0`, at most `c z` at `0`, and
somewhere above. -/
theorem exists_continuous_inverse_nonneg {Z : Type*} [TopologicalSpace Z] {F : Z → ℝ → ℝ}
    (hF : Continuous fun p : Z × ℝ => F p.1 (max p.2 0)) (hm : ∀ z, StrictMonoOn (F z) (Ici 0))
    {c : Z → ℝ} (hc : Continuous c) (h0 : ∀ z, F z 0 ≤ c z) (hex : ∀ z, ∃ s, 0 ≤ s ∧ c z ≤ F z s) :
    ∃ s : Z → ℝ, Continuous s ∧ (∀ z, 0 ≤ s z) ∧ (∀ z, F z (s z) = c z) ∧
      ∀ z, F z 0 = c z → s z = 0 := by
  let G : Z → ℝ → ℝ := fun z s => F z (max s 0) + min s 0
  have hG : Continuous fun p : Z × ℝ => G p.1 p.2 :=
    hF.add (continuous_snd.min continuous_const)
  have hGm : ∀ z, StrictMono (G z) := by
    intro z a b hab
    simp only [G]
    rcases le_or_gt b 0 with hb | hb
    · have ha : a ≤ 0 := hab.le.trans hb
      rw [max_eq_right hb, max_eq_right ha, min_eq_left hb, min_eq_left ha]; linarith
    · have h1 : F z (max a 0) < F z (max b 0) := by
        refine hm z (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) ?_
        rw [max_eq_left hb.le]; exact max_lt hab hb
      rw [min_eq_right hb.le]
      linarith [min_le_right a 0]
  have hG0 : ∀ z s, 0 ≤ s → G z s = F z s := fun z s hs => by
    simp only [G, max_eq_left hs, min_eq_right hs, add_zero]
  have hGc : ∀ z, Continuous (G z) := fun z => hG.comp (Continuous.prodMk_right z)
  obtain ⟨s, hs, hsF⟩ := exists_continuous_inverse hG hGm hc fun z => by
    obtain ⟨r, hr, hr'⟩ := hex z
    have h1 : G z 0 ≤ c z := by rw [hG0 z 0 le_rfl]; exact h0 z
    have h2 : c z ≤ G z r := by rw [hG0 z r hr]; exact hr'
    exact mem_range_of_exists_le_of_exists_ge (hGc z) ⟨0, h1⟩ ⟨r, h2⟩
  have hnn : ∀ z, 0 ≤ s z := by
    intro z
    by_contra h
    push Not at h
    have := hGm z h
    rw [hsF, hG0 z 0 le_rfl] at this
    exact absurd (h0 z) (not_le.2 this)
  refine ⟨s, hs, hnn, fun z => by rw [← hG0 z _ (hnn z)]; exact hsF z, fun z hz => ?_⟩
  apply (hGm z).injective
  rw [hsF, hG0 z 0 le_rfl, hz]

section Boost

variable {κ : Type*} [Fintype κ]

/-- The sums `∑ K_l / (S_l + h_l d)` decrease strictly in `d ≥ 0`. -/
theorem sum_div_lt {K S h : κ → ℝ} (hK : ∀ l, 0 ≤ K l) (hK' : ∃ l, 0 < K l) (hS : ∀ l, 0 < S l)
    (hh : ∀ l, 0 < h l) {d e : ℝ} (hd : 0 ≤ d) (hde : d < e) :
    ∑ l, K l / (S l + h l * e) < ∑ l, K l / (S l + h l * d) := by
  have hpos : ∀ l, 0 < S l + h l * d := fun l => by
    have := mul_nonneg (hh l).le hd; linarith [hS l]
  have hlt : ∀ l, S l + h l * d < S l + h l * e := fun l => by
    have := mul_lt_mul_of_pos_left hde (hh l); linarith
  obtain ⟨l₀, hl₀⟩ := hK'
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, ?_⟩
  · exact div_le_div_of_nonneg_left (hK l) (hpos l) (hlt l).le
  · exact div_lt_div_of_pos_left hl₀ (hpos l₀) (hlt l₀)

theorem exists_sum_div_lt {K S h : κ → ℝ} (hh : ∀ l, 0 < h l) {c : ℝ} (hc : 0 < c) :
    ∃ d₀ : ℝ, 0 ≤ d₀ ∧ ∑ l, K l / (S l + h l * d₀) < c := by
  have h1 : Tendsto (fun d : ℝ => ∑ l, K l / (S l + h l * d)) atTop (𝓝 (∑ _l : κ, 0)) := by
    refine tendsto_finsetSum _ fun l _ => Tendsto.const_div_atTop ?_ _
    exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (hh l))
  simp only [Finset.sum_const_zero] at h1
  obtain ⟨d, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 0)).exists
  exact ⟨d, h3, h2⟩

/-- The amount of mass that has to be added at one point. -/
theorem exists_boost {Z : Type*} [TopologicalSpace Z] {K S h : κ → Z → ℝ} {c : Z → ℝ}
    (hKc : ∀ l, Continuous (K l)) (hSc : ∀ l, Continuous (S l)) (hhc : ∀ l, Continuous (h l))
    (hc : Continuous c) (hK : ∀ l z, 0 ≤ K l z) (hK' : ∀ z, ∃ l, 0 < K l z) (hS : ∀ l z, 0 < S l z)
    (hh : ∀ l z, 0 < h l z) (hc0 : ∀ z, 0 < c z) (hle : ∀ z, c z ≤ ∑ l, K l z / S l z) :
    ∃ d : Z → ℝ, Continuous d ∧ (∀ z, 0 ≤ d z) ∧
      (∀ z, ∑ l, K l z / (S l z + h l z * d z) = c z) ∧
      ∀ z, ∑ l, K l z / S l z = c z → d z = 0 := by
  refine Exists.elim (exists_continuous_inverse_nonneg
    (F := fun z s => -∑ l, K l z / (S l z + h l z * s)) (c := fun z => -c z) ?_ ?_ hc.neg ?_ ?_) ?_
  · refine (continuous_finsetSum _ fun l _ => ?_).neg
    refine ((hKc l).comp continuous_fst).div (((hSc l).comp continuous_fst).add
      (((hhc l).comp continuous_fst).mul (continuous_snd.max continuous_const))) fun p => ?_
    have := mul_nonneg (hh l p.1).le (le_max_right p.2 0)
    have := hS l p.1
    linarith
  · intro z a ha b _ hab
    exact neg_lt_neg (sum_div_lt (fun l => hK l z) (hK' z) (fun l => hS l z) (fun l => hh l z)
      ha hab)
  · intro z
    simp only [mul_zero, add_zero]
    exact neg_le_neg (hle z)
  · intro z
    obtain ⟨d, hd, h⟩ := exists_sum_div_lt (K := fun l => K l z) (S := fun l => S l z)
      (fun l => hh l z) (hc0 z)
    exact ⟨d, hd, neg_le_neg h.le⟩
  · rintro d ⟨h1, h2, h3, h4⟩
    refine ⟨d, h1, h2, fun z => neg_injective (h3 z), fun z hz => h4 z ?_⟩
    simp only [mul_zero, add_zero, hz]

/-- **The step in the unit square.** The numbers `N_l < S_l` are the masses weighted by the first
coordinate, the numbers `0 < M_l < S_l` those weighted by the second one, and `S_l` the total
masses. Mass `d` at the corner `(1,0)` and mass `e` at the corner `(1,1)`, seen with weights `g_l`
and `h_l`, raise the mean first coordinate to a prescribed value below one and keep the mean second
coordinate. -/
theorem exists_step {Z : Type*} [TopologicalSpace Z] {a b : κ → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hb : ∀ l, 0 ≤ b l) (ha1 : ∑ l, a l = 1) (hb1 : ∑ l, b l = 1) {N M S g h : κ → Z → ℝ}
    {α : Z → ℝ} (hNc : ∀ l, Continuous (N l)) (hMc : ∀ l, Continuous (M l))
    (hSc : ∀ l, Continuous (S l)) (hgc : ∀ l, Continuous (g l)) (hhc : ∀ l, Continuous (h l))
    (hα : Continuous α) (hNS : ∀ l z, N l z < S l z) (hM : ∀ l z, 0 < M l z)
    (hMS : ∀ l z, M l z < S l z) (hg : ∀ l z, 0 < g l z) (hh : ∀ l z, 0 < h l z)
    (hα1 : ∀ z, α z < 1) (hle : ∀ z, ∑ l, a l * (N l z / S l z) ≤ α z) :
    ∃ d e : Z → ℝ, Continuous d ∧ Continuous e ∧ (∀ z, 0 ≤ d z) ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z, ∑ l, a l * ((N l z + g l z * d z + h l z * e z) / (S l z + g l z * d z + h l z * e z)) =
        α z) ∧
      (∀ z, ∑ l, b l * ((M l z + h l z * e z) / (S l z + g l z * d z + h l z * e z)) =
        ∑ l, b l * (M l z / S l z)) ∧
      ∀ z, ∑ l, a l * (N l z / S l z) = α z → d z = 0 ∧ e z = 0 := by
  have hS : ∀ l z, 0 < S l z := fun l z => (hM l z).trans (hMS l z)
  have pos_of : ∀ {a : κ → ℝ}, (∀ l, 0 ≤ a l) → ∑ l, a l = 1 → ∃ l, 0 < a l := by
    intro a ha ha1
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos fun l (_ : l ∈ Finset.univ) => hno l
    linarith
  obtain ⟨la, hla⟩ := pos_of ha ha1
  obtain ⟨lb, hlb⟩ := pos_of hb hb1
  -- complements to one
  have compl : ∀ (a : κ → ℝ), ∑ l, a l = 1 → ∀ (X Y : κ → ℝ), (∀ l, 0 < Y l) →
      ∑ l, a l * (X l / Y l) = 1 - ∑ l, a l * (Y l - X l) / Y l := by
    intro a ha1 X Y hY
    rw [← ha1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hY l).ne'
    field_simp; ring
  -- the inner choice of `e`, for each `d ≥ 0`
  have hgd : ∀ (l) (p : Z × ℝ), 0 ≤ g l p.1 * max p.2 0 := fun l p =>
    mul_nonneg (hg l p.1).le (le_max_right _ _)
  obtain ⟨E, hEc, hE0, hE, hEz⟩ := exists_boost (Z := Z × ℝ)
    (K := fun l p => b l * (S l p.1 - M l p.1 + g l p.1 * max p.2 0))
    (S := fun l p => S l p.1 + g l p.1 * max p.2 0) (h := fun l p => h l p.1)
    (c := fun p => 1 - ∑ l, b l * (M l p.1 / S l p.1)) (fun l => by fun_prop) (fun l => by fun_prop)
    (fun l => by fun_prop)
    (continuous_const.sub (continuous_finsetSum _ fun l _ => continuous_const.mul
      (((hMc l).comp continuous_fst).div ((hSc l).comp continuous_fst) fun p => (hS l p.1).ne')))
    (fun l p => mul_nonneg (hb l) (by linarith [hMS l p.1, hgd l p]))
    (fun p => ⟨lb, mul_pos hlb (by linarith [hMS lb p.1, hgd lb p])⟩)
    (fun l p => by linarith [hS l p.1, hgd l p]) (fun l p => hh l p.1)
    (fun p => by
      rw [compl b hb1 _ _ fun l => hS l p.1, sub_sub_cancel]
      refine Finset.sum_pos' (fun l _ => ?_) ⟨lb, Finset.mem_univ _, ?_⟩
      · exact div_nonneg (mul_nonneg (hb l) (by linarith [hMS l p.1])) (hS l p.1).le
      · exact div_pos (mul_pos hlb (by linarith [hMS lb p.1])) (hS lb p.1))
    (fun p => by
      rw [compl b hb1 _ _ fun l => hS l p.1, sub_sub_cancel]
      refine Finset.sum_le_sum fun l _ => ?_
      have h1 := hS l p.1
      have h2 := hgd l p
      have h3 := hM l p.1
      rw [div_le_div_iff₀ h1 (by linarith)]
      have h4 : 0 ≤ b l * (g l p.1 * max p.2 0 * M l p.1) :=
        mul_nonneg (hb l) (mul_nonneg h2 h3.le)
      nlinarith)
  -- `E` is monotone in `d`
  have hEmono : ∀ z, ∀ d ∈ Ici (0 : ℝ), ∀ d' ∈ Ici (0 : ℝ), d < d' → E (z, d) ≤ E (z, d') := by
    intro z d hd d' hd' hdd
    by_contra hlt
    push Not at hlt
    have e1 := hE (z, d)
    have e2 := hE (z, d')
    simp only [max_eq_left (mem_Ici.1 hd), max_eq_left (mem_Ici.1 hd')] at e1 e2
    have h1 : ∑ l, b l * (S l z - M l z + g l z * d) / (S l z + g l z * d + h l z * E (z, d)) <
        ∑ l, b l * (S l z - M l z + g l z * d') / (S l z + g l z * d' + h l z * E (z, d')) := by
      have hd0 : 0 ≤ d := hd
      have pos : ∀ l, 0 < S l z + g l z * d ∧ 0 < S l z + g l z * d' := fun l => by
        have := mul_nonneg (hg l z).le hd0
        have := mul_nonneg (hg l z).le (hd0.trans hdd.le)
        constructor <;> linarith [hS l z]
      refine lt_of_lt_of_le (sum_div_lt (fun l => mul_nonneg (hb l) ?_) ⟨lb, mul_pos hlb ?_⟩
        (fun l => (pos l).1) (fun l => hh l z) (hE0 (z, d')) hlt) (Finset.sum_le_sum fun l _ => ?_)
      · linarith [hMS l z, mul_nonneg (hg l z).le hd0]
      · linarith [hMS lb z, mul_nonneg (hg lb z).le hd0]
      · have h1 := mul_nonneg (hh l z).le (hE0 (z, d'))
        have h2 := mul_lt_mul_of_pos_left hdd (hg l z)
        rw [div_le_div_iff₀ (by linarith [(pos l).1]) (by linarith [(pos l).2])]
        have h3 := hM l z
        have h4 : 0 ≤ b l * ((g l z * d' - g l z * d) * (M l z + h l z * E (z, d'))) :=
          mul_nonneg (hb l) (mul_nonneg (by linarith) (by linarith))
        nlinarith
    rw [e1, e2] at h1
    exact lt_irrefl _ h1
  -- the outer choice of `d`
  let F : Z → ℝ → ℝ := fun z d => 1 - ∑ l, a l * (S l z - N l z) /
    (S l z + g l z * d + h l z * E (z, d))
  have hden : ∀ l z d, 0 ≤ d → 0 < S l z + g l z * d + h l z * E (z, d) := fun l z d hd => by
    have := mul_nonneg (hg l z).le hd
    have := mul_nonneg (hh l z).le (hE0 (z, d))
    linarith [hS l z]
  have hE00 : ∀ z, E (z, 0) = 0 := fun z => hEz (z, 0) (by
    simp only [max_self, mul_zero, add_zero]
    rw [compl b hb1 _ _ fun l => hS l z, sub_sub_cancel])
  have hF0 : ∀ z, F z 0 = ∑ l, a l * (N l z / S l z) := fun z => by
    simp only [F, hE00, mul_zero, add_zero]
    rw [compl a ha1 _ _ fun l => hS l z]
  refine Exists.elim (exists_continuous_inverse_nonneg (F := F) (c := α) ?_ ?_ hα
    (fun z => by rw [hF0]; exact hle z) ?_) ?_
  · -- continuity
    refine continuous_const.sub (continuous_finsetSum _ fun l _ => Continuous.div ?_ ?_ fun p =>
      (hden l p.1 _ (le_max_right _ _)).ne')
    · exact continuous_const.mul (((hSc l).comp continuous_fst).sub ((hNc l).comp continuous_fst))
    · refine (((hSc l).comp continuous_fst).add (((hgc l).comp continuous_fst).mul
        (continuous_snd.max continuous_const))).add (((hhc l).comp continuous_fst).mul ?_)
      exact hEc.comp (continuous_fst.prodMk (continuous_snd.max continuous_const))
  · -- strictly increasing
    intro z d hd d' hd' hdd
    refine sub_lt_sub_left (Finset.sum_lt_sum (fun l _ => ?_) ⟨la, Finset.mem_univ _, ?_⟩) _
    all_goals
      have h1 : ∀ l, S l z + g l z * d + h l z * E (z, d) <
          S l z + g l z * d' + h l z * E (z, d') := fun l => by
        have := mul_lt_mul_of_pos_left hdd (hg l z)
        have := mul_le_mul_of_nonneg_left (hEmono z d hd d' hd' hdd) (hh l z).le
        linarith
    · exact div_le_div_of_nonneg_left (mul_nonneg (ha l) (by linarith [hNS l z])) (hden l z d hd)
        (h1 l).le
    · exact div_lt_div_of_pos_left (mul_pos hla (by linarith [hNS la z])) (hden la z d hd) (h1 la)
  · -- the values approach one
    intro z
    obtain ⟨d, hd, h1⟩ := exists_sum_div_lt (K := fun l => a l * (S l z - N l z))
      (S := fun l => S l z) (fun l => hg l z) (show 0 < 1 - α z by linarith [hα1 z])
    refine ⟨d, hd, ?_⟩
    have h2 : ∑ l, a l * (S l z - N l z) / (S l z + g l z * d + h l z * E (z, d)) ≤
        ∑ l, a l * (S l z - N l z) / (S l z + g l z * d) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have := mul_nonneg (hg l z).le hd
      have := mul_nonneg (hh l z).le (hE0 (z, d))
      exact div_le_div_of_nonneg_left (mul_nonneg (ha l) (by linarith [hNS l z]))
        (by linarith [hS l z]) (by linarith)
    simp only [F]
    linarith
  · rintro d ⟨hdc, hd0, hdF, hdz⟩
    refine ⟨d, fun z => E (z, d z), hdc, hEc.comp (continuous_id.prodMk hdc), hd0,
      fun z => hE0 _, fun z => ?_, fun z => ?_, fun z hz => ?_⟩
    · rw [← hdF z, compl a ha1 _ _ fun l => hden l z _ (hd0 z)]
      simp only [F]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by congr 2; ring
    · have := hE (z, d z)
      simp only [max_eq_left (hd0 z)] at this
      rw [compl b hb1 _ _ fun l => hden l z _ (hd0 z)]
      have h2 : ∑ l, b l *
          (S l z + g l z * d z + h l z * E (z, d z) - (M l z + h l z * E (z, d z))) /
          (S l z + g l z * d z + h l z * E (z, d z)) = 1 - ∑ l, b l * (M l z / S l z) := by
        rw [← this]
        exact Finset.sum_congr rfl fun l _ => by congr 2; ring
      rw [h2, sub_sub_cancel]
    · have := hdz z ((hF0 z).trans hz)
      refine ⟨this, ?_⟩
      change E (z, d z) = 0
      rw [this]; exact hE00 z

end Boost

end LinearConstraintsConnectedFibresAllDrawings
