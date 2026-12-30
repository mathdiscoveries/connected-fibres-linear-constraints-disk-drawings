/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Defs
public import LinearConstraintsConnectedFibresAllDrawings.Log
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Cells of a simplicial complex and charts to the unit disk

Closed and open cells in barycentric coordinates, a chart of the underlying space onto the closed
unit disk of `ℂ`, and the increments of the argument along edges, seen from a point.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V]

/-- The closed cell of a finite set of vertices, in barycentric coordinates. -/
def cell (f : Finset V) : Set (V → ℝ) :=
  {t | (∀ v, 0 ≤ t v) ∧ ∑ v, t v = 1 ∧ ∀ v, v ∉ f → t v = 0}

theorem convex_cell (f : Finset V) : Convex ℝ (cell f) := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · have := mul_nonneg ha (hx0 v); have := mul_nonneg hb (hy0 v)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx1, hy1]; linarith
  · simp [hx2 v hv, hy2 v hv]

theorem cell_mono {f g : Finset V} (h : f ⊆ g) : cell f ⊆ cell g :=
  fun _ ht => ⟨ht.1, ht.2.1, fun v hv => ht.2.2 v fun hf => hv (h hf)⟩

theorem isClosed_cell (f : Finset V) : IsClosed (cell f) := by
  have h : cell f = {t | ∀ v, 0 ≤ t v} ∩ ({t | ∑ v, t v = 1} ∩ {t | ∀ v, v ∉ f → t v = 0}) := by
    ext t; simp [cell]
  rw [h]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (by fun_prop) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const

theorem mem_underlyingSpace_iff {K : AbstractSimplicialComplex V} {t : V → ℝ} :
    t ∈ underlyingSpace K ↔ ∃ f ∈ K.faces, t ∈ cell f :=
  ⟨fun ⟨h0, h1, f, hf, h⟩ => ⟨f, hf, h0, h1, h⟩, fun ⟨f, hf, h0, h1, h⟩ => ⟨h0, h1, f, hf, h⟩⟩

theorem cell_subset {K : AbstractSimplicialComplex V} {f : Finset V} (hf : f ∈ K.faces) :
    cell f ⊆ underlyingSpace K := fun _ ht => mem_underlyingSpace_iff.2 ⟨f, hf, ht⟩

theorem face_mono {K : AbstractSimplicialComplex V} {f g : Finset V} (hf : f ∈ K.faces)
    (h : g ⊆ f) (hg : g.Nonempty) : g ∈ K.faces := (K.isRelLowerSet_faces hf).2 h hg

theorem face_nonempty {K : AbstractSimplicialComplex V} {f : Finset V} (hf : f ∈ K.faces) :
    f.Nonempty := (K.isRelLowerSet_faces hf).1

/-- A point of the underlying space with positive coordinates on `f` lies in a cell of a face that
contains `f`. -/
theorem exists_face_of_pos {K : AbstractSimplicialComplex V} {f : Finset V} {t : V → ℝ}
    (ht : t ∈ underlyingSpace K) (hp : ∀ v ∈ f, 0 < t v) : ∃ g ∈ K.faces, f ⊆ g ∧ t ∈ cell g := by
  obtain ⟨g, hg, htg⟩ := mem_underlyingSpace_iff.1 ht
  refine ⟨g, hg, fun v hv => ?_, htg⟩
  by_contra h
  exact (hp v hv).ne' (htg.2.2 v h)

/-- The barycentre of a cell. -/
def bary (f : Finset V) : V → ℝ := by
  classical exact fun v => if v ∈ f then (f.card : ℝ)⁻¹ else 0

theorem bary_pos {f : Finset V} {v : V} (hv : v ∈ f) : 0 < bary f v := by
  classical
  have : 0 < f.card := Finset.card_pos.2 ⟨v, hv⟩
  simp only [bary, hv, ite_true]; positivity

theorem bary_mem {f : Finset V} (hf : f.Nonempty) : bary f ∈ cell f := by
  classical
  have h : (f.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hf).ne'
  refine ⟨fun v => ?_, ?_, fun v hv => by simp [bary, hv]⟩
  · by_cases hv : v ∈ f
    · exact (bary_pos hv).le
    · simp [bary, hv]
  · simp [bary, Finset.sum_ite_mem, h]

variable [DecidableEq V]

/-- The point of a vertex. -/
def vx (v : V) : V → ℝ := Pi.single v 1

theorem vx_mem {f : Finset V} {v : V} (hv : v ∈ f) : vx v ∈ cell f := by
  refine ⟨fun w => ?_, by simp [vx], fun w hw => ?_⟩
  · by_cases h : w = v
    · subst h; simp [vx]
    · simp [vx, h]
  · have : w ≠ v := fun h => hw (h ▸ hv)
    simp [vx, this]

theorem vx_self (v : V) : vx v v = 1 := by simp [vx]

theorem vx_ne {v w : V} (h : w ≠ v) : vx v w = 0 := by simp [vx, h]

theorem vx_injective : Function.Injective (vx : V → V → ℝ) := by
  intro v w h
  by_contra hne
  have := congrFun h v
  rw [vx_self, vx_ne hne] at this
  exact one_ne_zero this

/-- A point of a cell of at most one vertex is a vertex point. -/
theorem eq_vx_of_mem_cell {f : Finset V} {t : V → ℝ} (ht : t ∈ cell f) (hf : f.card ≤ 1) :
    ∃ v ∈ f, t = vx v := by
  obtain ⟨h0, h1, h2⟩ := ht
  have hne : f.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp [h2] at h1
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hf (Finset.card_pos.2 hne))
  refine ⟨v, by simp, ?_⟩
  have hz : ∀ w, w ≠ v → t w = 0 := fun w hw => h2 w (by simpa using hw)
  funext w
  by_cases hw : w = v
  · subst hw
    rw [vx_self, ← h1, Finset.sum_eq_single w (fun u _ hu => hz u hu) (by simp)]
  · rw [vx_ne hw, hz w hw]

/-- A point of the cell of `f`, positive at `a`, is not in a cell without `a`. -/
theorem not_mem_cell {g : Finset V} {t : V → ℝ} {a : V} (ha : 0 < t a) (hg : a ∉ g) :
    t ∉ cell g := fun h => ha.ne' (h.2.2 a hg)

/-- A chart of the underlying space of `K` onto the closed unit disk of `ℂ`, with its inverse, for
which the points on the unit circle are those of the edges `{a, b}` with `Bd a b`. -/
structure DiskChart (K : AbstractSimplicialComplex V) (Bd : V → V → Prop) where
  /-- The chart. -/
  ζ : (V → ℝ) → ℂ
  /-- Its inverse. -/
  ρ : ℂ → V → ℝ
  cont : ContinuousOn ζ (underlyingSpace K)
  cont_inv : ContinuousOn ρ (Metric.closedBall 0 1)
  norm_le : ∀ t ∈ underlyingSpace K, ‖ζ t‖ ≤ 1
  inv_mem : ∀ z : ℂ, ‖z‖ ≤ 1 → ρ z ∈ underlyingSpace K
  left_inv : ∀ t ∈ underlyingSpace K, ρ (ζ t) = t
  right_inv : ∀ z : ℂ, ‖z‖ ≤ 1 → ζ (ρ z) = z
  bd_ne : ∀ a b, Bd a b → a ≠ b
  bd_face : ∀ a b, Bd a b → {a, b} ∈ K.faces
  norm_eq : ∀ t ∈ underlyingSpace K, ‖ζ t‖ = 1 ↔ ∃ a b, Bd a b ∧ t ∈ cell {a, b}

namespace DiskChart

variable {K : AbstractSimplicialComplex V} {Bd : V → V → Prop} (Z : DiskChart K Bd)
include Z

theorem ζ_ne {s t : V → ℝ} (hs : s ∈ underlyingSpace K) (ht : t ∈ underlyingSpace K)
    (h : s ≠ t) : Z.ζ s - Z.ζ t ≠ 0 := by
  intro h0
  apply h
  rw [← Z.left_inv s hs, ← Z.left_inv t ht, sub_eq_zero.1 h0]

/-- There is no logarithm of `ζ - ζ y` near a point `y` that goes to the open disk. -/
theorem no_log {y : V → ℝ} (hy : y ∈ underlyingSpace K) (h1 : ‖Z.ζ y‖ < 1) {A : Set (V → ℝ)}
    (hA : A ∈ 𝓝[underlyingSpace K] y) :
    ¬ ∃ g, IsLogOn g (fun x => Z.ζ x - Z.ζ y) (A \ {y}) := by
  rintro ⟨g, hg, hgF⟩
  have hball : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (Z.ζ y) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa using h1))
      Metric.ball_subset_closedBall
  have hc : ContinuousAt Z.ρ (Z.ζ y) := Z.cont_inv.continuousAt hball
  have hev : ∀ᶠ z in 𝓝 (Z.ζ y), Z.ρ z ∈ A ∧ ‖z‖ ≤ 1 := by
    have h2 : Tendsto Z.ρ (𝓝 (Z.ζ y)) (𝓝[underlyingSpace K] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa [ContinuousAt, Z.left_inv y hy] using hc, ?_⟩
      filter_upwards [hball] with z hz
      exact Z.inv_mem z (by simpa using hz)
    filter_upwards [h2 hA, hball] with z hz hz'
    exact ⟨hz, by simpa using hz'⟩
  obtain ⟨ε, hε, hεA⟩ := Metric.eventually_nhds_iff.1 hev
  have hcirc : ∀ s : ℝ,
        dist (Z.ζ y + ((ε / 2 : ℝ) : ℂ) * Complex.exp (s * Complex.I)) (Z.ζ y) < ε := by
    intro s
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  let w : ℝ → ℂ := fun s => Z.ζ y + ((ε / 2 : ℝ) : ℂ) * Complex.exp (s * Complex.I)
  have hw : Continuous w := by fun_prop
  have hρw : Continuous fun s => Z.ρ (w s) :=
    Z.cont_inv.comp_continuous hw fun s => mem_closedBall_zero_iff.2 (hεA (hcirc s)).2
  have hne : ∀ s, Z.ρ (w s) ≠ y := by
    intro s h
    have : w s = Z.ζ y := by rw [← h, Z.right_inv _ (hεA (hcirc s)).2]
    have h3 : ((ε / 2 : ℝ) : ℂ) * Complex.exp (s * Complex.I) = 0 := by
      simpa [w] using this
    rcases mul_eq_zero.1 h3 with h | h
    · have : ε / 2 = 0 := by exact_mod_cast h
      linarith
    · exact Complex.exp_ne_zero _ h
  refine no_log_circle (r := ε / 2) (G := fun s => g (Z.ρ (w s)))
    (hg.comp_continuous hρw fun s => ⟨(hεA (hcirc s)).1, hne s⟩) (fun s => ?_) (by linarith) ?_
  · rw [hgF _ ⟨(hεA (hcirc s)).1, hne s⟩]
    simp only [Z.right_inv _ (hεA (hcirc s)).2, add_sub_cancel_left]
  · have : w (2 * Real.pi) = w 0 := by
      simp only [w, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    simp only [this]

/-- The increment of `log (ζ - ζ y)` along the edge from `a` to `b`. -/
def inc (y : V → ℝ) (a b : V) : ℂ :=
  logIncr fun s => Z.ζ (AffineMap.lineMap (vx a) (vx b) (s : ℝ)) - Z.ζ y

omit Z in
theorem lineMap_mem {C : Set (V → ℝ)} (hC : Convex ℝ C) {p q : V → ℝ} (hp : p ∈ C) (hq : q ∈ C)
    (s : unitInterval) : AffineMap.lineMap p q (s : ℝ) ∈ C := by
  refine hC.segment_subset hp hq ?_
  rw [segment_eq_image_lineMap]
  exact ⟨s, s.2, rfl⟩

omit Z in
theorem edge_line (a b : V) (s : unitInterval) :
    AffineMap.lineMap (vx a) (vx b) (s : ℝ) ∈ cell {a, b} :=
  lineMap_mem (convex_cell _) (vx_mem (by simp)) (vx_mem (by simp)) s

omit [Fintype V] Z in
theorem continuous_line (a b : V) :
    Continuous fun s : unitInterval => AffineMap.lineMap (k := ℝ) (vx a) (vx b) (s : ℝ) := by
  exact AffineMap.lineMap_continuous.comp continuous_subtype_val

theorem inc_eq {C : Set (V → ℝ)} {y : V → ℝ} {g : (V → ℝ) → ℂ}
    (hg : IsLogOn g (fun x => Z.ζ x - Z.ζ y) C) {a b : V} (h : cell {a, b} ⊆ C) :
    Z.inc y a b = g (vx b) - g (vx a) := by
  have := logIncr_eq (f := fun s => Z.ζ (AffineMap.lineMap (vx a) (vx b) (s : ℝ)) - Z.ζ y)
    (g := fun s => g (AffineMap.lineMap (vx a) (vx b) (s : ℝ)))
    (hg.1.comp_continuous (continuous_line a b) fun s => h (edge_line a b s))
    (fun s => hg.2 _ (h (edge_line a b s)))
  simpa [inc] using this

theorem continuousOn_sub {C : Set (V → ℝ)} (hC : C ⊆ underlyingSpace K) (y : V → ℝ) :
    ContinuousOn (fun x => Z.ζ x - Z.ζ y) C := (Z.cont.mono hC).sub continuousOn_const

/-- A logarithm of `ζ - ζ y` on a star-shaped set of the underlying space without `y`. -/
theorem exists_log_star {C : Set (V → ℝ)} {c : V → ℝ} (hC : StarConvex ℝ c C) (hc : c ∈ C)
    (hK : C ⊆ underlyingSpace K) {y : V → ℝ} (hy : y ∈ underlyingSpace K) (hyC : y ∉ C) :
    ∃ g, IsLogOn g (fun x => Z.ζ x - Z.ζ y) C :=
  exists_isLogOn_starConvex hC hc (Z.continuousOn_sub hK y) fun _ hz =>
    Z.ζ_ne (hK hz) hy fun h => hyC (h ▸ hz)

/-- A logarithm of `ζ - ζ y` on a convex set of the underlying space without `y`. -/
theorem exists_log_convex {C : Set (V → ℝ)} (hC : Convex ℝ C)
    (hK : C ⊆ underlyingSpace K) {y : V → ℝ} (hy : y ∈ underlyingSpace K) (hyC : y ∉ C) :
    ∃ g, IsLogOn g (fun x => Z.ζ x - Z.ζ y) C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, continuousOn_empty _, by simp⟩
  · exact Z.exists_log_star (hC.starConvex hc) hc hK hy hyC

theorem exp_inc {a b : V} (hab : {a, b} ∈ K.faces) {y : V → ℝ} (hy : y ∈ underlyingSpace K)
    (h : y ∉ cell {a, b}) :
    Complex.exp (Z.inc y a b) = (Z.ζ (vx b) - Z.ζ y) / (Z.ζ (vx a) - Z.ζ y) := by
  obtain ⟨g, hg⟩ := Z.exists_log_convex (convex_cell _) (cell_subset hab) hy h
  rw [Z.inc_eq hg subset_rfl, Complex.exp_sub, hg.2 _ (vx_mem (by simp)),
    hg.2 _ (vx_mem (by simp))]

theorem inc_symm {a b : V} (hab : {a, b} ∈ K.faces) {y : V → ℝ} (hy : y ∈ underlyingSpace K)
    (h : y ∉ cell {a, b}) : Z.inc y b a = - Z.inc y a b := by
  obtain ⟨g, hg⟩ := Z.exists_log_convex (convex_cell _) (cell_subset hab) hy h
  rw [Z.inc_eq hg subset_rfl, Z.inc_eq hg (by rw [Finset.pair_comm])]; ring

/-- The increments around a triangle add up to zero, seen from a point off a face containing it. -/
theorem inc_triangle {f : Finset V} (hf : f ∈ K.faces) {a b c : V} (ha : a ∈ f) (hb : b ∈ f)
    (hc : c ∈ f) {y : V → ℝ} (hy : y ∈ underlyingSpace K) (h : y ∉ cell f) :
    Z.inc y a b + Z.inc y b c + Z.inc y c a = 0 := by
  obtain ⟨g, hg⟩ := Z.exists_log_convex (convex_cell _) (cell_subset hf) hy h
  have hs : ∀ u v, u ∈ f → v ∈ f → cell {u, v} ⊆ cell f := fun u v hu hv =>
    cell_mono (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption)
  rw [Z.inc_eq hg (hs a b ha hb), Z.inc_eq hg (hs b c hb hc), Z.inc_eq hg (hs c a hc ha)]; ring

theorem continuousOn_inc {a b : V} (hab : {a, b} ∈ K.faces) {Y : Set (V → ℝ)}
    (hY : Y ⊆ underlyingSpace K) (h : ∀ y ∈ Y, y ∉ cell {a, b}) :
    ContinuousOn (fun y => Z.inc y a b) Y := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_logIncr (Y := Y)
    (F := fun p => Z.ζ (AffineMap.lineMap (vx a) (vx b) (p.2 : ℝ)) - Z.ζ p.1) ?_ ?_
  · refine Continuous.sub ?_ ?_
    · exact Z.cont.comp_continuous ((continuous_line a b).comp continuous_snd)
        fun p => cell_subset hab (edge_line a b _)
    · exact Z.cont.comp_continuous (by fun_prop) fun p => hY p.1.2
  · rintro ⟨y, s⟩
    refine Z.ζ_ne (cell_subset hab (edge_line a b _)) (hY y.2) fun h' => h y y.2 ?_
    exact h' ▸ edge_line a b s

/-- Seen from a point on the unit circle all increments come from one logarithm. -/
theorem exists_log_boundary {y : V → ℝ} (hy : y ∈ underlyingSpace K) (h1 : ‖Z.ζ y‖ = 1) :
    ∃ g, IsLogOn g (fun x => Z.ζ x - Z.ζ y) (underlyingSpace K \ {y}) := by
  have hy0 : Z.ζ y ≠ 0 := by intro h; simp [h] at h1
  have hre : ∀ x ∈ underlyingSpace K \ {y}, 1 - Z.ζ x / Z.ζ y ∈ Complex.slitPlane := by
    rintro x ⟨hx, hxy⟩
    left
    have hn : ‖Z.ζ x / Z.ζ y‖ ≤ 1 := by rw [norm_div, h1, div_one]; exact Z.norm_le x hx
    have hne : Z.ζ x / Z.ζ y ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hy0] at h
      exact Z.ζ_ne hx hy (by simpa using hxy) (by rw [h, sub_self])
    set w := Z.ζ x / Z.ζ y
    have h2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have := Complex.sq_norm w
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg w]
    have h3 : w.re < 1 := by
      by_contra h
      push Not at h
      have h4 : w.re = 1 := by nlinarith [sq_nonneg w.im]
      have h5 : w.im = 0 := by rw [h4] at h2; nlinarith [sq_nonneg w.im]
      exact hne (Complex.ext (by simpa using h4) (by simpa using h5))
    simpa using h3
  refine ⟨fun x => Complex.log (-Z.ζ y) + Complex.log (1 - Z.ζ x / Z.ζ y), ?_, fun x hx => ?_⟩
  · refine continuousOn_const.add (ContinuousOn.clog ?_ hre)
    exact continuousOn_const.sub ((Z.cont.mono sdiff_subset).div_const _)
  · rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hy0),
      Complex.exp_log (Complex.slitPlane_ne_zero (hre x hx))]
    field_simp; ring

end DiskChart

end LinearConstraintsConnectedFibresAllDrawings
