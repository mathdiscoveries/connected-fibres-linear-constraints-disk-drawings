/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Cells

/-!
# Local structure of a triangulated disk

For a complex with a chart onto the closed unit disk: every face lies in a triangle, no face has
more than three vertices. The increments of the argument around a triangle do not add up to zero
when seen from its open cell, and add up to zero when seen from outside its closed cell. This is
used for the number of triangles at an edge.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The points of positive coordinates on `f` form a neighbourhood. -/
theorem pos_mem_nhds {f : Finset V} {y : V → ℝ} (h : ∀ v ∈ f, 0 < y v) :
    ∀ᶠ t in 𝓝 y, ∀ v ∈ f, 0 < t v := by
  rw [Filter.eventually_all_finset]
  intro v hv
  exact (continuous_apply v).continuousAt.eventually (lt_mem_nhds (h v hv))

/-- `f` is a maximal face. -/
def IsMaxFace (K : AbstractSimplicialComplex V) (f : Finset V) : Prop :=
  f ∈ K.faces ∧ ∀ g ∈ K.faces, f ⊆ g → g = f

theorem exists_maxFace {K : AbstractSimplicialComplex V} {f : Finset V} (hf : f ∈ K.faces) :
    ∃ g, IsMaxFace K g ∧ f ⊆ g := by
  obtain ⟨g, hg, hmax⟩ := (Set.toFinite {g | g ∈ K.faces ∧ f ⊆ g}).exists_maximalFor
    Finset.card _ ⟨f, hf, subset_rfl⟩
  refine ⟨g, ⟨hg.1, fun g' hg' h => ?_⟩, hg.2⟩
  exact (Finset.eq_of_subset_of_card_le h (hmax ⟨hg', hg.2.trans h⟩ (Finset.card_le_card h))).symm

theorem IsMaxFace.cell_mem_nhds {K : AbstractSimplicialComplex V} {f : Finset V}
    (hf : IsMaxFace K f) {y : V → ℝ} (h : ∀ v ∈ f, 0 < y v) :
    cell f ∈ 𝓝[underlyingSpace K] y := by
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [pos_mem_nhds h] with t ht htK
  obtain ⟨g, hg, hfg, htg⟩ := exists_face_of_pos htK ht
  rwa [hf.2 g hg hfg] at htg

/-- The points `t` with `t v * y w ≤ t w * y v` for all `w ∈ f`. If `v ∈ f` and `y` is positive on
`f`, this says that among the ratios `t w / y w` with `w ∈ f` the one at `v` is smallest. That `t`
is in the cell of `f` is not part of the definition. -/
def coneSet (f : Finset V) (y : V → ℝ) (v : V) : Set (V → ℝ) :=
  {t | ∀ w ∈ f, t v * y w ≤ t w * y v}

theorem isClosed_coneSet (f : Finset V) (y : V → ℝ) (v : V) : IsClosed (coneSet f y v) := by
  simp only [coneSet, Set.ofPred_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

section Cone

variable {f : Finset V} {y : V → ℝ} (hy : y ∈ cell f) (hp : ∀ v ∈ f, 0 < y v)
include hy hp

theorem sum_cell {t : V → ℝ} (ht : t ∈ cell f) : ∑ v ∈ f, t v = 1 := by
  rw [← ht.2.1]
  exact Finset.sum_subset (Finset.subset_univ f) fun v _ hv => ht.2.2 v hv

theorem lt_of_mem_coneSet {t : V → ℝ} (ht : t ∈ cell f) (hne : t ≠ y) {v : V} (hv : v ∈ f)
    (h : t ∈ coneSet f y v) : t v < y v := by
  by_contra hlt
  push Not at hlt
  apply hne
  have hge : ∀ w ∈ f, y w ≤ t w := by
    intro w hw
    have h1 := h w hw
    have h2 := mul_le_mul_of_nonneg_right hlt (hp w hw).le
    have h3 : y w * y v ≤ t w * y v := by nlinarith
    exact le_of_mul_le_mul_right h3 (hp v hv)
  have hs : ∑ w ∈ f, y w = ∑ w ∈ f, t w := by rw [sum_cell hy hp hy, sum_cell hy hp ht]
  have := (Finset.sum_eq_sum_iff_of_le hge).1 hs
  funext w
  by_cases hw : w ∈ f
  · exact (this w hw).symm
  · rw [hy.2.2 w hw, ht.2.2 w hw]

theorem convex_cone {v : V} (hv : v ∈ f) : Convex ℝ ((cell f \ {y}) ∩ coneSet f y v) := by
  have h : (cell f \ {y}) ∩ coneSet f y v = cell f ∩ (coneSet f y v ∩ {t | t v < y v}) := by
    ext t
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h3, lt_of_mem_coneSet hy hp h1 h2 hv h3⟩
    · rintro ⟨h1, h3, h4⟩
      exact ⟨⟨h1, fun h => (show t v < y v from h4).ne (congrFun (show t = y from h) v)⟩, h3⟩
  rw [h]
  refine (convex_cell f).inter (Convex.inter ?_ ?_)
  · intro a ha b hb r s hr hs hrs w hw
    have h1 := mul_le_mul_of_nonneg_left (ha w hw) hr
    have h2 := mul_le_mul_of_nonneg_left (hb w hw) hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · exact convex_halfSpace_lt (f := fun t : V → ℝ => t v) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

theorem cone_cover : cell f \ {y} ⊆ ⋃ v : f, coneSet f y v := by
  rintro t ⟨ht, -⟩
  have hne : f.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_cell hy hp hy
    simp [h] at this
  obtain ⟨v, hv, hmin⟩ := f.exists_min_image (fun v => t v / y v) hne
  refine mem_iUnion.2 ⟨⟨v, hv⟩, fun w hw => ?_⟩
  have := hmin w hw
  rwa [div_le_div_iff₀ (hp v hv) (hp w hw)] at this

theorem vx_mem_cone {u v : V} (hu : u ∈ f) (hv : v ∈ f) (h : u ≠ v) :
    vx u ∈ (cell f \ {y}) ∩ coneSet f y v := by
  refine ⟨⟨vx_mem hu, fun h' => ?_⟩, fun w hw => ?_⟩
  · have := congrFun (show vx u = y from h') v
    rw [vx_ne h.symm] at this
    exact (hp v hv).ne this
  · rw [vx_ne h.symm, zero_mul]
    exact mul_nonneg ((vx_mem hu).1 w) (hp v hv).le

end Cone

namespace DiskChart

variable {K : AbstractSimplicialComplex V} {Bd : V → V → Prop} (Z : DiskChart K Bd)
include Z

/-- The increments around the triangle `a, b, c`, seen from `y`. -/
def triTurn (y : V → ℝ) (a b c : V) : ℂ := Z.inc y a b + Z.inc y b c + Z.inc y c a

/-- If `y` is in the open cell of a face `f` whose number of vertices is not three, or if the
increments around the triangle `f` add up to zero, then `ζ - ζ y` has a logarithm on the cell
without `y`. -/
theorem exists_log_cell {f : Finset V} (hf : f ∈ K.faces) {y : V → ℝ} (hy : y ∈ cell f)
    (hp : ∀ v ∈ f, 0 < y v)
    (h : f.card ≠ 3 ∨ ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ f = {a, b, c} ∧ Z.triTurn y a b c = 0) :
    ∃ g, IsLogOn g (fun x => Z.ζ x - Z.ζ y) (cell f \ {y}) := by
  have hyK := cell_subset hf hy
  have hex : ∀ v : f, ∃ g, IsLogOn g (fun x => Z.ζ x - Z.ζ y) ((cell f \ {y}) ∩ coneSet f y v) :=
    fun v => Z.exists_log_convex (convex_cone hy hp v.2)
      (fun t ht => cell_subset hf ht.1.1) hyK fun h => h.1.2 rfl
  choose g hg using hex
  -- it is enough to find the constants
  suffices hc : ∃ c : f → ℂ, (∀ v, Complex.exp (c v) = 1) ∧ ∀ v w : f, v ≠ w →
      ∀ t ∈ cell f \ {y}, t ∈ coneSet f y v → t ∈ coneSet f y w → g v t + c v = g w t + c w by
    obtain ⟨c, hc1, hc2⟩ := hc
    refine exists_isLogOn_glue (E := fun v : f => coneSet f y v) (fun v => isClosed_coneSet _ _ _)
      (cone_cover hy hp) (g := fun v t => g v t + c v)
      (fun v => ⟨(hg v).1.add continuousOn_const, fun z hz => ?_⟩) fun v w t ht hv hw => ?_
    · rw [Complex.exp_add, hc1, mul_one, (hg v).2 z hz]
    · by_cases hvw : v = w
      · subst hvw; rfl
      · exact hc2 v w hvw t ht hv hw
  -- two logarithms differ by a constant on the intersection of two pieces
  have huniq : ∀ v w : f, ∀ s ∈ cell f \ {y}, ∀ t ∈ cell f \ {y}, s ∈ coneSet f y v →
      s ∈ coneSet f y w → t ∈ coneSet f y v → t ∈ coneSet f y w →
      g v s - g w s = g v t - g w t := by
    intro v w s hs t ht h1 h2 h3 h4
    refine log_unique_on (A := ((cell f \ {y}) ∩ coneSet f y v) ∩ ((cell f \ {y}) ∩ coneSet f y w))
      ((convex_cone hy hp v.2).inter (convex_cone hy hp w.2)).isPreconnected
      ((hg v).1.mono inter_subset_left) ((hg w).1.mono inter_subset_right)
      (fun z hz => by rw [(hg v).2 z hz.1, (hg w).2 z hz.2]) ⟨⟨hs, h1⟩, hs, h2⟩ ⟨⟨ht, h3⟩, ht, h4⟩
  have hexp : ∀ v w : f, ∀ s ∈ cell f \ {y}, s ∈ coneSet f y v → s ∈ coneSet f y w →
      Complex.exp (g v s - g w s) = 1 := by
    intro v w s hs h1 h2
    rw [Complex.exp_sub, (hg v).2 s ⟨hs, h1⟩, (hg w).2 s ⟨hs, h2⟩, div_self]
    exact Z.ζ_ne (cell_subset hf hs.1) hyK hs.2
  rcases h with h | ⟨a, b, c, hab, hbc, hac, rfl, hz⟩
  · rcases lt_or_gt_of_ne h with h | h
    · -- at most two vertices: the pieces are disjoint
      refine ⟨0, by simp, fun v w hvw t ht h1 h2 => ?_⟩
      exfalso
      have hvw' : (v : V) ≠ w := fun h => hvw (Subtype.ext h)
      have hfe : f = {v.1, w.1} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          exacts [v.2, w.2]
        · rw [Finset.card_pair hvw']; omega
      have e1 := sum_cell hy hp hy
      have e2 := sum_cell hy hp ht.1
      have l1 := lt_of_mem_coneSet hy hp ht.1 ht.2 v.2 h1
      have l2 := lt_of_mem_coneSet hy hp ht.1 ht.2 w.2 h2
      rw [hfe, Finset.sum_pair hvw'] at e1 e2
      linarith
    · -- at least four vertices
      have hpick : ∀ v w u : f, ∃ x ∈ f, x ≠ v ∧ x ≠ w ∧ x ≠ u := by
        intro v w u
        have hlt : ({v.1, w.1, u.1} : Finset V).card < f.card :=
          lt_of_le_of_lt Finset.card_le_three h
        obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
        exact ⟨x, hx, hx'⟩
      obtain ⟨v₀, hv₀⟩ : f.Nonempty := Finset.card_pos.1 (by omega)
      let o : f := ⟨v₀, hv₀⟩
      choose x hxf hx1 hx2 _ using fun v : f => hpick v o o
      have mem : ∀ (z : V) (hz : z ∈ f) (v : f), z ≠ v →
          vx z ∈ cell f \ {y} ∧ vx z ∈ coneSet f y v :=
        fun z hz v hzv => vx_mem_cone hy hp hz v.2 hzv
      refine ⟨fun v => g o (vx (x v)) - g v (vx (x v)), fun v => ?_, fun v w _ t ht h1 h2 => ?_⟩
      · exact hexp o v _ (mem _ (hxf v) v (hx1 v)).1 (mem _ (hxf v) o (hx2 v)).2
          (mem _ (hxf v) v (hx1 v)).2
      · obtain ⟨z, hzf, hz1, hz2, hz3⟩ := hpick v w o
        have e1 := huniq v w t ht _ (mem z hzf v hz1).1 h1 h2
          (mem z hzf v hz1).2 (mem z hzf w hz2).2
        have e2 := huniq o v _ (mem z hzf v hz1).1 _ (mem _ (hxf v) v (hx1 v)).1 (mem z hzf o hz3).2
          (mem z hzf v hz1).2 (mem _ (hxf v) o (hx2 v)).2 (mem _ (hxf v) v (hx1 v)).2
        have e3 := huniq o w _ (mem z hzf v hz1).1 _ (mem _ (hxf w) w (hx1 w)).1 (mem z hzf o hz3).2
          (mem z hzf w hz2).2 (mem _ (hxf w) o (hx2 w)).2 (mem _ (hxf w) w (hx1 w)).2
        simp only
        linear_combination e1 - e2 + e3
  · -- a triangle with total increment zero
    have ha : a ∈ ({a, b, c} : Finset V) := by simp
    have hb : b ∈ ({a, b, c} : Finset V) := by simp
    have hc : c ∈ ({a, b, c} : Finset V) := by simp
    have mem : ∀ (z : V) (hz : z ∈ ({a, b, c} : Finset V)) (v : ({a, b, c} : Finset V)), z ≠ v →
        vx z ∈ cell {a, b, c} \ {y} ∧ vx z ∈ coneSet {a, b, c} y v :=
      fun z hz v hzv => vx_mem_cone hy hp hz v.2 hzv
    have hinc : ∀ (u v : V) (hu : u ∈ ({a, b, c} : Finset V)) (hv : v ∈ ({a, b, c} : Finset V))
        (w : ({a, b, c} : Finset V)), u ≠ w → v ≠ w → Z.inc y u v = g w (vx v) - g w (vx u) := by
      intro u v hu hv w huw hvw
      refine Z.inc_eq (hg w) ?_
      intro t ht
      have h0 : ∀ x ∈ ({a, b, c} : Finset V), x ≠ u → x ≠ v → t x = 0 := fun x _ h1 h2 =>
        ht.2.2 x (by simp [h1, h2])
      have h1 : t w = 0 := h0 w w.2 huw.symm hvw.symm
      refine ⟨⟨cell_mono ?_ ht, fun h => ?_⟩, fun x hx => ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [show t = y from h] at h1
        exact (hp w w.2).ne' h1
      · rw [h1, zero_mul]; exact mul_nonneg (ht.1 x) (hp w w.2).le
    let A : ({a, b, c} : Finset V) := ⟨a, ha⟩
    let B : ({a, b, c} : Finset V) := ⟨b, hb⟩
    let C : ({a, b, c} : Finset V) := ⟨c, hc⟩
    have i1 := hinc a b ha hb C hac hbc
    have i2 := hinc b c hb hc A hab.symm hac.symm
    have i3 := hinc c a hc ha B hbc.symm hab
    simp only [triTurn, i1, i2, i3] at hz
    have hAB : A ≠ B := fun h => hab (congrArg Subtype.val h)
    have hAC : A ≠ C := fun h => hac (congrArg Subtype.val h)
    have hBC : B ≠ C := fun h => hbc (congrArg Subtype.val h)
    let k : ({a, b, c} : Finset V) → ℂ := fun v =>
      if v = A then 0 else if v = B then g A (vx c) - g B (vx c) else g A (vx b) - g C (vx b)
    have kA : k A = 0 := by simp [k]
    have kB : k B = g A (vx c) - g B (vx c) := by simp [k, hAB.symm]
    have kC : k C = g A (vx b) - g C (vx b) := by simp [k, hAC.symm, hBC.symm]
    have hall : ∀ v : ({a, b, c} : Finset V), v = A ∨ v = B ∨ v = C := by
      rintro ⟨v, hv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have cA := mem c hc A hac.symm
    have cB := mem c hc B hbc.symm
    have bA := mem b hb A hab.symm
    have bC := mem b hb C hbc
    have aB := mem a ha B hab
    have aC := mem a ha C hac
    have eAB : ∀ t ∈ cell {a, b, c} \ {y}, t ∈ coneSet {a, b, c} y A →
        t ∈ coneSet {a, b, c} y B → g A t + k A = g B t + k B := by
      intro t ht h1 h2
      rw [kA, kB]
      linear_combination huniq A B t ht _ cA.1 h1 h2 cA.2 cB.2
    have eAC : ∀ t ∈ cell {a, b, c} \ {y}, t ∈ coneSet {a, b, c} y A →
        t ∈ coneSet {a, b, c} y C → g A t + k A = g C t + k C := by
      intro t ht h1 h2
      rw [kA, kC]
      linear_combination huniq A C t ht _ bA.1 h1 h2 bA.2 bC.2
    have eBC : ∀ t ∈ cell {a, b, c} \ {y}, t ∈ coneSet {a, b, c} y B →
        t ∈ coneSet {a, b, c} y C → g B t + k B = g C t + k C := by
      intro t ht h1 h2
      rw [kB, kC]
      linear_combination huniq B C t ht _ aB.1 h1 h2 aB.2 aC.2 + hz
    refine ⟨k, fun v => ?_, fun v w hvw t ht h1 h2 => ?_⟩
    · rcases hall v with rfl | rfl | rfl
      · rw [kA, Complex.exp_zero]
      · rw [kB]; exact hexp A B _ cA.1 cA.2 cB.2
      · rw [kC]; exact hexp A C _ bA.1 bA.2 bC.2
    · rcases hall v with rfl | rfl | rfl <;> rcases hall w with rfl | rfl | rfl
      · rfl
      · exact eAB t ht h1 h2
      · exact eAC t ht h1 h2
      · exact (eAB t ht h2 h1).symm
      · rfl
      · exact eBC t ht h1 h2
      · exact (eAC t ht h2 h1).symm
      · exact (eBC t ht h2 h1).symm
      · rfl

/-- The open cell of a maximal face contains a point that goes to the open disk. -/
theorem exists_inner_point {f : Finset V} (hf : IsMaxFace K f) :
    ∃ y ∈ cell f, (∀ v ∈ f, 0 < y v) ∧ ‖Z.ζ y‖ < 1 := by
  have hb := bary_mem (face_nonempty hf.1)
  have hbp : ∀ v ∈ f, 0 < bary f v := fun v hv => bary_pos hv
  have hbK := cell_subset hf.1 hb
  let γ : ℝ → ℂ := fun s => (1 - s : ℝ) * Z.ζ (bary f)
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ ≤ 1 - s := by
    intro s hs
    have := Z.norm_le _ hbK
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
    nlinarith [hs.2, norm_nonneg (Z.ζ (bary f))]
  have hc : ContinuousWithinAt (fun s => Z.ρ (γ s)) (Icc 0 1) 0 := by
    have : ContinuousOn (fun s => Z.ρ (γ s)) (Icc 0 1) :=
      Z.cont_inv.comp (by fun_prop) fun s hs => by
        simpa using (hγ s hs).trans (by linarith [hs.1])
    exact this 0 (by simp)
  have h0 : Z.ρ (γ 0) = bary f := by simp [γ, Z.left_inv _ hbK]
  have hmem : cell f ∩ {t | ∀ v ∈ f, 0 < t v} ∈ 𝓝[underlyingSpace K] (bary f) :=
    inter_mem (hf.cell_mem_nhds hbp) (mem_nhdsWithin_of_mem_nhds (pos_mem_nhds hbp))
  have ht : Tendsto (fun s => Z.ρ (γ s)) (𝓝[Icc 0 1] 0) (𝓝[underlyingSpace K] (bary f)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [ContinuousWithinAt, h0] using hc, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Z.inv_mem _ ((hγ s hs).trans (by linarith [hs.1]))
  have hne : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc (by norm_num)]
    simp
  have hev := (ht.mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)) hmem
  obtain ⟨s, hs, hs'⟩ := ((show ∀ᶠ s in 𝓝[Ioc (0 : ℝ) 1] 0, Z.ρ (γ s) ∈
    cell f ∩ {t | ∀ v ∈ f, 0 < t v} from hev).and self_mem_nhdsWithin).exists
  have hn := hγ s (Ioc_subset_Icc_self hs')
  refine ⟨_, hs.1, hs.2, ?_⟩
  rw [Z.right_inv _ (hn.trans (by linarith [hs'.1]))]
  linarith [hs'.1]

/-- Maximal faces are triangles. -/
theorem card_maxFace {f : Finset V} (hf : IsMaxFace K f) : f.card = 3 := by
  by_contra h
  obtain ⟨y, hy, hp, h1⟩ := Z.exists_inner_point hf
  exact Z.no_log (cell_subset hf.1 hy) h1 (hf.cell_mem_nhds hp)
    (Z.exists_log_cell hf.1 hy hp (Or.inl h))

theorem exists_triangle {f : Finset V} (hf : f ∈ K.faces) :
    ∃ g ∈ K.faces, g.card = 3 ∧ f ⊆ g := by
  obtain ⟨g, hg, hfg⟩ := exists_maxFace hf
  exact ⟨g, hg.1, Z.card_maxFace hg, hfg⟩

theorem card_le_three {f : Finset V} (hf : f ∈ K.faces) : f.card ≤ 3 := by
  obtain ⟨g, -, hg, hfg⟩ := Z.exists_triangle hf
  exact hg ▸ Finset.card_le_card hfg

theorem isMaxFace_of_card {f : Finset V} (hf : f ∈ K.faces) (h : f.card = 3) : IsMaxFace K f :=
  ⟨hf, fun _ hg hfg => (Finset.eq_of_subset_of_card_le hfg (h ▸ Z.card_le_three hg)).symm⟩

/-- Points of the open cell of a triangle go to the open disk. -/
theorem norm_lt_of_card {f : Finset V} (hf : f ∈ K.faces) (h : f.card = 3) {y : V → ℝ}
    (hy : y ∈ cell f) (hp : ∀ v ∈ f, 0 < y v) : ‖Z.ζ y‖ < 1 := by
  refine lt_of_le_of_ne (Z.norm_le _ (cell_subset hf hy)) fun h1 => ?_
  obtain ⟨a, b, -, hab⟩ := (Z.norm_eq _ (cell_subset hf hy)).1 h1
  have hsub : f ⊆ {a, b} := fun v hv => by
    by_contra h'
    exact (hp v hv).ne' (hab.2.2 v h')
  have := Finset.card_le_card hsub
  have := Finset.card_le_two (a := a) (b := b)
  omega

/-- The increments around a triangle do not add up to zero, seen from its open cell. -/
theorem triTurn_ne_zero {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hf : {a, b, c} ∈ K.faces) {y : V → ℝ} (hy : y ∈ cell {a, b, c})
    (hp : ∀ v ∈ ({a, b, c} : Finset V), 0 < y v) : Z.triTurn y a b c ≠ 0 := by
  intro h
  have h3 : ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact Z.no_log (cell_subset hf hy) (Z.norm_lt_of_card hf h3 hy hp)
    ((Z.isMaxFace_of_card hf h3).cell_mem_nhds hp)
    (Z.exists_log_cell hf hy hp (Or.inr ⟨a, b, c, hab, hbc, hac, rfl, h⟩))

theorem triTurn_eq_zero {a b c : V} (hf : {a, b, c} ∈ K.faces) {y : V → ℝ}
    (hy : y ∈ underlyingSpace K) (h : y ∉ cell {a, b, c}) : Z.triTurn y a b c = 0 :=
  Z.inc_triangle hf (by simp) (by simp) (by simp) hy h

end DiskChart

end LinearConstraintsConnectedFibresAllDrawings
