/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Faces

/-!
# Classification of the row spaces

Condition (c), that maximal faces always have a common point, is equivalent to condition (d), the
list of four cases. The proof follows Section 2 of the written proof, and takes limits of maximal
faces in the place of normal cones.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology Filter

variable {P : MarkedConvexPolygon} {k : ℕ} {U : Submodule ℝ (Fin k → Plane)}

theorem finrank_eq_two (h2 : 2 ≤ Module.finrank ℝ U) {f g : Fin k → Plane}
    (h : ∀ u ∈ U, ∃ σ τ : ℝ, u = σ • f + τ • g) : Module.finrank ℝ U = 2 := by
  refine le_antisymm ?_ h2
  classical
  have h1 : U ≤ Submodule.span ℝ (({f, g} : Finset (Fin k → Plane)) : Set (Fin k → Plane)) := by
    intro u hu
    obtain ⟨σ, τ, rfl⟩ := h u hu
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact (Submodule.finrank_mono h1).trans ((finrank_span_finset_le_card _).trans
    Finset.card_le_two)

/-- The last step of both parts of the classification: the two lists of nonnegative coefficients are
divided by their sums. -/
theorem fourCases_box (h2 : 2 ≤ Module.finrank ℝ U) {ξ η : Plane} (h : cr ξ η ≠ 0)
    {pp pm mp mm : Plane}
    (h1 : pp ∈ maxFace P ξ ∧ pp ∈ maxFace P η) (h2' : pm ∈ maxFace P ξ ∧ pm ∈ maxFace P (-η))
    (h3 : mp ∈ maxFace P (-ξ) ∧ mp ∈ maxFace P η)
    (h4 : mm ∈ maxFace P (-ξ) ∧ mm ∈ maxFace P (-η)) {a b : Fin k → ℝ} (ha : ∀ l, 0 ≤ a l)
    (hb : ∀ l, 0 ≤ b l) {i j : Fin k} (hi : 0 < a i) (hj : 0 < b j)
    (hU : ∀ u, u ∈ U ↔ ∃ σ τ : ℝ, ∀ l, u l = (σ * a l) • ξ + (τ * b l) • η) :
    FourCases P U := by
  obtain ⟨X, Y, hXY, α, β, hα, hβ, hX, hY⟩ := exists_squareCoordinates h h1 h2' h3 h4
  have sa : 0 < ∑ l, a l := Finset.sum_pos' (fun l _ => ha l) ⟨i, Finset.mem_univ _, hi⟩
  have sb : 0 < ∑ l, b l := Finset.sum_pos' (fun l _ => hb l) ⟨j, Finset.mem_univ _, hj⟩
  refine Or.inr (Or.inr (Or.inr ⟨?_, X, Y, hXY, fun l => a l / ∑ l, a l, fun l => b l / ∑ l, b l,
    fun l => div_nonneg (ha l) sa.le, fun l => div_nonneg (hb l) sb.le, ?_, ?_, fun u => ?_⟩))
  · refine finrank_eq_two h2 (f := fun l => a l • ξ) (g := fun l => b l • η) fun u hu => ?_
    obtain ⟨σ, τ, h⟩ := (hU u).1 hu
    exact ⟨σ, τ, funext fun l => by simp [h l, smul_smul]⟩
  · rw [← Finset.sum_div, div_self sa.ne']
  · rw [← Finset.sum_div, div_self sb.ne']
  · rw [hU]
    constructor
    · rintro ⟨σ, τ, h⟩
      refine ⟨σ * (∑ l, a l) / α, τ * (∑ l, b l) / β, fun l => ?_⟩
      rw [h l, hX, hY, smul_smul, smul_smul]
      congr 2 <;> field_simp
    · rintro ⟨σ, τ, h⟩
      refine ⟨σ / (∑ l, a l) * α, τ / (∑ l, b l) * β, fun l => ?_⟩
      rw [h l, hX, hY, smul_smul, smul_smul]
      congr 2 <;> field_simp

/-- Under condition (c), if one coordinate projection of `U` is onto, then `U` is in case (iii) or
(iv). -/
theorem fourCases_of_surjective (hc : CommonMaxFaces P U) (h2 : 2 ≤ Module.finrank ℝ U) {j : Fin k}
    {f g : Fin k → Plane} (hf : f ∈ U) (hg : g ∈ U) (hfg : cr (f j) (g j) ≠ 0) :
    FourCases P U := by
  -- the projection is injective
  have onto : ∀ v : Plane, ∃ u ∈ U, u j = v := fun v =>
    ⟨_, add_mem (U.smul_mem (cr v (g j) / cr (f j) (g j)) hf)
      (U.smul_mem (cr (f j) v / cr (f j) (g j)) hg), (cr_combo hfg v).symm⟩
  have inj : ∀ w ∈ U, w j = 0 → w = 0 := by
    intro w hw hwj
    obtain ⟨u, p, hp, hu⟩ := exists_exposing P
    obtain ⟨x, hx, hxj⟩ := onto u
    have hall : ∀ t : ℝ, ∀ l, p ∈ maxFace P (x l + t • w l) := by
      intro t
      obtain ⟨p', hp'⟩ := hc _ (add_mem hx (U.smul_mem t hw))
      have : p' = p := hu _ (by have := hp' j; simpa [hwj, hxj] using this)
      rw [this] at hp'; exact hp'
    funext l
    refine eq_zero_of_const (P := P) (p := p) fun z hz => ?_
    by_contra hne
    have h1 := (mem_maxFace.1
      (hall (-(inner ℝ (x l) (p - z) + 1) / inner ℝ (w l) (p - z)) l)).2 z hz
    rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hne] at h1
    linarith
  choose x hxU hxj using onto
  have uniq : ∀ u ∈ U, u = x (u j) := fun u hu =>
    sub_eq_zero.1 (inj _ (sub_mem hu (hxU _)) (by simp [hxj]))
  have xadd : ∀ v w, x (v + w) = x v + x w := fun v w => by
    have := uniq _ (add_mem (hxU v) (hxU w)); simpa [hxj] using this.symm
  have xsmul : ∀ (c : ℝ) v, x (c • v) = c • x v := fun c v => by
    have := uniq _ (U.smul_mem c (hxU v)); simpa [hxj] using this.symm
  -- each direction gives a common point that is last in that direction
  have lim : ∀ (n d : Plane) (l : Fin k), ∃ p, p ∈ maxFace P n ∧ p ∈ maxFace P (x n l) ∧
      ∀ q ∈ maxFace P n, inner ℝ d q ≤ (inner ℝ d p : ℝ) := by
    intro n d l
    have hε : ∀ N : ℕ, ∃ p, p ∈ maxFace P (n + (1 / ((N : ℝ) + 1)) • d) ∧
        p ∈ maxFace P (x n l + (1 / ((N : ℝ) + 1)) • x d l) := by
      intro N
      obtain ⟨p, hp⟩ := hc _ (hxU (n + (1 / ((N : ℝ) + 1)) • d))
      refine ⟨p, by have := hp j; rwa [hxj] at this, ?_⟩
      have := hp l
      rwa [xadd, xsmul] at this
    choose p hp hp' using hε
    obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ := P.isCompact.tendsto_subseq fun N => (hp N).1
    have h0 : Tendsto (fun N => 1 / ((φ N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have pass : ∀ a b : Plane, (∀ N : ℕ, p N ∈ maxFace P (a + (1 / ((N : ℝ) + 1)) • b)) →
        p₀ ∈ maxFace P a := by
      intro a b hab
      refine ⟨hp₀, fun z hz => ?_⟩
      have h1 : Tendsto (fun N => inner ℝ (a + (1 / ((φ N : ℝ) + 1)) • b) z) atTop
          (𝓝 (inner ℝ (a + (0 : ℝ) • b) z)) :=
        ((tendsto_const_nhds.add (h0.smul tendsto_const_nhds)).inner tendsto_const_nhds)
      have h2 : Tendsto (fun N => inner ℝ (a + (1 / ((φ N : ℝ) + 1)) • b) (p (φ N))) atTop
          (𝓝 (inner ℝ (a + (0 : ℝ) • b) p₀)) :=
        ((tendsto_const_nhds.add (h0.smul tendsto_const_nhds)).inner hlim)
      have := le_of_tendsto_of_tendsto' h1 h2 fun N => (hab (φ N)).2 z hz
      simpa using this
    refine ⟨p₀, pass n d hp, pass _ _ hp', fun q hq => ?_⟩
    have h2 : Tendsto (fun N => (inner ℝ d (p (φ N)) : ℝ)) atTop (𝓝 (inner ℝ d p₀)) :=
      tendsto_const_nhds.inner hlim
    refine ge_of_tendsto' h2 fun N => ?_
    have a1 := (hp (φ N)).2 q hq.1
    have a2 := hq.2 _ (hp (φ N)).1
    have a3 : 0 < 1 / ((φ N : ℝ) + 1) := by positivity
    simp only [inner_add_left, real_inner_smul_left] at a1
    exact le_of_mul_le_mul_left (by linarith) a3
  -- the edge normals are eigenvectors with nonnegative eigenvalues
  have eig : ∀ (l : Fin k) (q : Fin P.m), ∃ c : ℝ, 0 ≤ c ∧
      x (sideNormal P q) l = c • sideNormal P q := by
    intro l q
    let d := P.p q - P.p (P.next q)
    have hd : d ≠ 0 := sub_ne_zero.2 (P.p_ne (P.next_ne q).symm)
    obtain ⟨p, h1, h1', h1''⟩ := lim (sideNormal P q) d l
    obtain ⟨p', h2, h2', h2''⟩ := lim (sideNormal P q) (-d) l
    have hne : p - p' ≠ 0 := by
      intro h0
      have a1 := h1'' _ (mem_sideNormal q)
      have a2 := h2'' _ (mem_sideNormal_next q)
      rw [inner_neg_left, inner_neg_left] at a2
      have a3 : 0 < (inner ℝ d d : ℝ) := real_inner_self_pos.2 hd
      have a4 : (inner ℝ d d : ℝ) = inner ℝ d (P.p q) - inner ℝ d (P.p (P.next q)) :=
        inner_sub_right _ _ _
      rw [sub_eq_zero.1 h0] at a1
      linarith
    obtain ⟨c, hc⟩ := parallel_of_inner (sideNormal_ne q) hne (maxFace_inner h1 h2)
      (maxFace_inner h1' h2')
    refine ⟨c, ?_, hc⟩
    by_contra hc0
    push Not at hc0
    rw [hc] at h1'
    exact maxFace_disjoint_neg (sideNormal_ne q) hc0 h1 h1'
  choose e he0 he using eig
  have e1 : ∀ q, e j q = 1 := fun q => by
    have h := he j q
    rw [hxj] at h
    have h1 : (1 - e j q) • sideNormal P q = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    linarith [(smul_eq_zero.1 h1).resolve_right (sideNormal_ne q)]
  have hx : ∀ {a b : Fin P.m}, cr (sideNormal P a) (sideNormal P b) ≠ 0 → ∀ v l,
      x v l = (cr v (sideNormal P b) / cr (sideNormal P a) (sideNormal P b) * e l a) •
        sideNormal P a + (cr (sideNormal P a) v / cr (sideNormal P a) (sideNormal P b) * e l b) •
        sideNormal P b := by
    intro a b hab v l
    conv_lhs => rw [cr_combo hab v, xadd, xsmul, xsmul]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, he, he, smul_smul, smul_smul]
  obtain ⟨a, b, hab⟩ := exists_sideNormal_cr P
  by_cases h3 : ∃ q, cr (sideNormal P a) (sideNormal P q) ≠ 0 ∧
      cr (sideNormal P b) (sideNormal P q) ≠ 0
  · -- three directions: all maps are scalar
    obtain ⟨q, haq, hbq⟩ := h3
    have eq1 : ∀ l, e l a = e l b := by
      intro l
      have h1 := hx hab (sideNormal P q) l
      rw [he] at h1
      have h4 := cr_combo hab (sideNormal P q)
      set s := cr (sideNormal P q) (sideNormal P b) / cr (sideNormal P a) (sideNormal P b)
      set t := cr (sideNormal P a) (sideNormal P q) / cr (sideNormal P a) (sideNormal P b)
      have hs : s ≠ 0 := div_ne_zero (fun h => hbq (by simp only [cr] at h ⊢; linarith)) hab
      have ht : t ≠ 0 := div_ne_zero haq hab
      have h5 : (s * (e l q - e l a)) • sideNormal P a + (t * (e l q - e l b)) • sideNormal P b
          = 0 := by
        have : (e l q) • (s • sideNormal P a + t • sideNormal P b) =
            (s * e l a) • sideNormal P a + (t * e l b) • sideNormal P b := by rw [← h4]; exact h1
        rw [← sub_eq_zero.2 this]; module
      have c1 := congrArg (fun v => cr v (sideNormal P b)) h5
      have c2 := congrArg (fun v => cr (sideNormal P a) v) h5
      have d1 : s * (e l q - e l a) * cr (sideNormal P a) (sideNormal P b) = 0 := by
        simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at c1 ⊢
        linarith
      have d2 : t * (e l q - e l b) * cr (sideNormal P a) (sideNormal P b) = 0 := by
        simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at c2 ⊢
        linarith
      have d1 := ((mul_eq_zero.1 d1).resolve_right hab)
      have d2 := ((mul_eq_zero.1 d2).resolve_right hab)
      linarith [(mul_eq_zero.1 d1).resolve_left hs, (mul_eq_zero.1 d2).resolve_left ht]
    have hs : ∀ v l, x v l = e l a • v := by
      intro v l
      rw [hx hab v l, ← eq1 l]
      conv_rhs => rw [cr_combo hab v]
      rw [smul_add, smul_smul, smul_smul, mul_comm _ (e l a), mul_comm _ (e l a)]
    have sa : 0 < ∑ l, e l a :=
      Finset.sum_pos' (fun l _ => he0 l a) ⟨j, Finset.mem_univ _, by rw [e1]; exact one_pos⟩
    refine Or.inr (Or.inr (Or.inl ⟨?_, fun l => e l a / ∑ l, e l a,
      fun l => div_nonneg (he0 l a) sa.le, by rw [← Finset.sum_div, div_self sa.ne'],
      fun u => ⟨fun hu => ⟨(∑ l, e l a) • u j, fun l => ?_⟩, ?_⟩⟩))
    · refine finrank_eq_two h2 (f := x (EuclideanSpace.single 0 1))
        (g := x (EuclideanSpace.single 1 1)) fun u hu => ⟨u j 0, u j 1, ?_⟩
      rw [← xsmul, ← xsmul, ← xadd]
      conv_lhs => rw [uniq u hu]
      congr 1
      apply plane_ext <;> simp
    · rw [smul_smul, div_mul_cancel₀ _ sa.ne', ← hs, ← uniq u hu]
    · rintro ⟨v, hv⟩
      have : u = x ((∑ l, e l a)⁻¹ • v) := by
        funext l
        rw [hs, hv, smul_smul]; rfl
      rw [this]; exact hxU _
  · -- two directions: a parallelogram
    push Not at h3
    have hN : ∀ q, cr (sideNormal P a) (sideNormal P q) = 0 ∨
        cr (sideNormal P b) (sideNormal P q) = 0 := fun q => by
      by_cases h : cr (sideNormal P a) (sideNormal P q) = 0
      · exact Or.inl h
      · exact Or.inr (h3 q h)
    have neg : ∀ v w : Plane, cr (-v) w = -cr v w := fun v w => by
      simp only [cr, PiLp.neg_apply]; ring
    have neg' : ∀ v w : Plane, cr v (-w) = -cr v w := fun v w => by
      simp only [cr, PiLp.neg_apply]; ring
    obtain ⟨pp, h1⟩ := exists_corner hab hN
    obtain ⟨pm, h2'⟩ := exists_corner (P := P) (ξ := sideNormal P a) (η := -sideNormal P b)
      (by rwa [neg', neg_ne_zero]) (fun q => by rw [neg, neg_eq_zero]; exact hN q)
    obtain ⟨mp, h3⟩ := exists_corner (P := P) (ξ := -sideNormal P a) (η := sideNormal P b)
      (by rwa [neg, neg_ne_zero]) (fun q => by rw [neg, neg_eq_zero]; exact hN q)
    obtain ⟨mm, h4⟩ := exists_corner (P := P) (ξ := -sideNormal P a) (η := -sideNormal P b)
      (by rwa [neg, neg', neg_neg]) (fun q => by
        rw [neg, neg, neg_eq_zero, neg_eq_zero]; exact hN q)
    refine fourCases_box h2 hab h1 h2' h3 h4 (a := fun l => e l a) (b := fun l => e l b)
      (fun l => he0 l a) (fun l => he0 l b) (i := j) (j := j) (by simp only [e1, one_pos])
      (by simp only [e1, one_pos]) fun u => ⟨fun hu => ?_, ?_⟩
    · exact ⟨_, _, fun l => (congrFun (uniq u hu) l).trans (hx hab (u j) l)⟩
    · rintro ⟨σ, τ, h⟩
      have : u = x (σ • sideNormal P a + τ • sideNormal P b) := by
        funext l
        rw [xadd, xsmul, xsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, he, he, h l, smul_smul,
          smul_smul]
      rw [this]; exact hxU _

/-- Under condition (c), if no coordinate projection of `U` is onto and the dimension is at least
two, then `U` is in case (iv). -/
theorem fourCases_of_lines (hc : CommonMaxFaces P U) (h2 : 2 ≤ Module.finrank ℝ U)
    (hr : ∀ (j : Fin k), ∀ f ∈ U, ∀ g ∈ U, cr (f j) (g j) = 0) : FourCases P U := by
  -- two tuples, each zero where the other one is not
  obtain ⟨u₀, hu₀, hu₀n⟩ : ∃ u ∈ U, u ≠ 0 := by
    by_contra hno
    push Not at hno
    have : U = ⊥ := (Submodule.eq_bot_iff U).2 hno
    rw [this, finrank_bot] at h2; omega
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu₀n
  have hi : u₀ i ≠ 0 := hi
  obtain ⟨g, hg, hgi, hgn⟩ : ∃ g ∈ U, g i = 0 ∧ g ≠ 0 := by
    by_contra hno
    push Not at hno
    have : ∀ u ∈ U, ∃ σ τ : ℝ, u = σ • u₀ + τ • 0 := by
      intro u hu
      obtain ⟨c, hc⟩ := parallel_of_cr hi (hr i u₀ hu₀ u hu)
      refine ⟨c, 0, ?_⟩
      have := hno _ (sub_mem hu (U.smul_mem c hu₀)) (by simp [hc])
      rw [sub_eq_zero.1 this]; simp
    have h1 : U ≤ Submodule.span ℝ {u₀} := fun u hu => by
      obtain ⟨σ, τ, h⟩ := this u hu
      rw [h, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have := (Submodule.finrank_mono h1).trans (finrank_span_singleton hu₀n).le
    omega
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hgn
  have hj : g j ≠ 0 := hj
  obtain ⟨c, hcj⟩ := parallel_of_cr hj (hr j g hg u₀ hu₀)
  obtain ⟨f, hf, hfi, hfj⟩ : ∃ f ∈ U, f i = u₀ i ∧ f j = 0 :=
    ⟨u₀ - c • g, sub_mem hu₀ (U.smul_mem c hg), by simp [hgi], by simp [hcj]⟩
  rw [← hfi] at hi
  -- the corners
  have common : ∀ s t : ℝ, ∃ p, (p ∈ maxFace P (s • f i) ∧ p ∈ maxFace P (t • g j)) := by
    intro s t
    obtain ⟨p, hp⟩ := hc _ (add_mem (U.smul_mem s hf) (U.smul_mem t hg))
    exact ⟨p, by simpa [hgi] using hp i, by simpa [hfj] using hp j⟩
  have hcr : cr (f i) (g j) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := parallel_of_cr hi h0
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hj hc
    obtain ⟨p, h1, h2⟩ := common 1 (-c)
    rw [one_smul] at h1
    rw [hc, smul_smul] at h2
    exact maxFace_disjoint_neg hi (by nlinarith [mul_self_pos.2 hc0]) h1 h2
  -- the common point is the same for all positive multiples
  have corner : ∀ s t : ℝ, s ≠ 0 → t ≠ 0 → ∃ p, p ∈ maxFace P (s • f i) ∧
      p ∈ maxFace P (t • g j) ∧ ∀ w ∈ U, w i = 0 → w j = 0 → ∀ a b : ℝ, 0 < a → 0 < b → ∀ l,
        p ∈ maxFace P (w l + (a * s) • f l + (b * t) • g l) := by
    intro s t hs ht
    obtain ⟨p, h1, h2⟩ := common s t
    refine ⟨p, h1, h2, fun w hw hwi hwj a b ha hb => ?_⟩
    obtain ⟨p', hp'⟩ := hc _ (add_mem (add_mem hw (U.smul_mem (a * s) hf)) (U.smul_mem (b * t) hg))
    have e1 := hp' i
    have e2 := hp' j
    simp only [Pi.add_apply, Pi.smul_apply, hgi, hfj, hwi, hwj, smul_zero, add_zero, zero_add]
      at e1 e2
    have e1 := maxFace_smul (inv_pos.2 ha).le e1
    have e2 := maxFace_smul (inv_pos.2 hb).le e2
    rw [smul_smul, inv_mul_cancel_left₀ ha.ne'] at e1
    rw [smul_smul, inv_mul_cancel_left₀ hb.ne'] at e2
    have : p' - p = 0 := by
      refine eq_zero_of_inner (a := s • f i) (b := t • g j) ?_ (maxFace_inner e1 h1)
        (maxFace_inner e2 h2)
      have : cr (s • f i) (t • g j) = s * t * cr (f i) (g j) := by
        simp only [cr, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero hs ht) hcr
    rw [sub_eq_zero.1 this] at hp'
    exact hp'
  have n1 : (-1 : ℝ) ≠ 0 := by norm_num
  obtain ⟨pp, a1, a2, a3⟩ := corner 1 1 one_ne_zero one_ne_zero
  obtain ⟨pm, b1, b2, b3⟩ := corner 1 (-1) one_ne_zero n1
  obtain ⟨mp, c1, c2, c3⟩ := corner (-1) 1 n1 one_ne_zero
  obtain ⟨mm, d1, d2, d3⟩ := corner (-1) (-1) n1 n1
  -- a common point of the maximal faces of the entries of `w`, `s • f` and `t • g`
  have limf : ∀ {s t : ℝ} {p : Plane}, (∀ w ∈ U, w i = 0 → w j = 0 → ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ l, p ∈ maxFace P (w l + (a * s) • f l + (b * t) • g l)) → ∀ w ∈ U, w i = 0 → w j = 0 →
      ∀ l, p ∈ maxFace P (w l) ∧ p ∈ maxFace P (s • f l) ∧ p ∈ maxFace P (t • g l) := by
    intro s t p h w hw hwi hwj l
    refine ⟨?_, ?_, ?_⟩
    · refine maxFace_limit (v := s • f l + t • g l) fun ε hε => ?_
      have := h w hw hwi hwj ε ε hε hε l
      rwa [mul_smul, mul_smul, add_assoc, ← smul_add] at this
    · refine maxFace_limit (v := t • g l) fun ε hε => ?_
      have := h 0 U.zero_mem rfl rfl 1 ε one_pos hε l
      rwa [Pi.zero_apply, zero_add, one_mul, mul_smul] at this
    · refine maxFace_limit (v := s • f l) fun ε hε => ?_
      have := h 0 U.zero_mem rfl rfl ε 1 hε one_pos l
      rwa [Pi.zero_apply, zero_add, one_mul, mul_smul, add_comm] at this
  -- two different corners on each side
  have dist : ∀ {u p q : Plane}, u ≠ 0 → p ∈ maxFace P ((1 : ℝ) • u) →
      q ∈ maxFace P ((-1 : ℝ) • u) → p - q ≠ 0 := by
    intro u p q hu hp hq h0
    rw [one_smul] at hp
    rw [← sub_eq_zero.1 h0] at hq
    exact maxFace_disjoint_neg hu (by norm_num) hp hq
  have hfl : ∀ l, ∃ c : ℝ, 0 ≤ c ∧ f l = c • f i := by
    intro l
    have e1 := (limf a3 0 U.zero_mem rfl rfl l).2.1
    have e2 := (limf b3 0 U.zero_mem rfl rfl l).2.1
    obtain ⟨c, hc⟩ := parallel_of_inner hi (dist hj a2 b2)
      (by simpa using maxFace_inner a1 b1) (by simpa using maxFace_inner e1 e2)
    refine ⟨c, ?_, hc⟩
    by_contra h0
    push Not at h0
    rw [one_smul] at e1 a1
    rw [hc] at e1
    exact maxFace_disjoint_neg hi h0 a1 e1
  have hgl : ∀ l, ∃ c : ℝ, 0 ≤ c ∧ g l = c • g j := by
    intro l
    have e1 := (limf a3 0 U.zero_mem rfl rfl l).2.2
    have e2 := (limf c3 0 U.zero_mem rfl rfl l).2.2
    obtain ⟨c, hc⟩ := parallel_of_inner hj (dist hi a1 c1)
      (by simpa using maxFace_inner a2 c2) (by simpa using maxFace_inner e1 e2)
    refine ⟨c, ?_, hc⟩
    by_contra h0
    push Not at h0
    rw [one_smul] at e1 a2
    rw [hc] at e1
    exact maxFace_disjoint_neg hj h0 a2 e1
  choose a ha0 ha using hfl
  choose b hb0 hb using hgl
  have pos1 : ∀ {c : ℝ} {v : Plane}, v ≠ 0 → v = c • v → c = 1 := by
    intro c v hv h
    have : (1 - c) • v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    linarith [(smul_eq_zero.1 this).resolve_right hv]
  simp only [one_smul, neg_smul] at a1 a2 b1 b2 c1 c2 d1 d2
  refine fourCases_box h2 hcr ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩ ha0 hb0 (i := i) (j := j)
    (by rw [pos1 hi (ha i)]; exact one_pos) (by rw [pos1 hj (hb j)]; exact one_pos)
    fun u => ⟨fun hu => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := parallel_of_cr hi (hr i f hf u hu)
    obtain ⟨τ, hτ⟩ := parallel_of_cr hj (hr j g hg u hu)
    refine ⟨σ, τ, fun l => ?_⟩
    set w := u - σ • f - τ • g with hw
    have hwU : w ∈ U := sub_mem (sub_mem hu (U.smul_mem σ hf)) (U.smul_mem τ hg)
    have hwi : w i = 0 := by simp [hw, hσ, hgi]
    have hwj : w j = 0 := by simp [hw, hτ, hfj]
    have m1 := (limf a3 w hwU hwi hwj l).1
    have m2 := (limf b3 w hwU hwi hwj l).1
    have m3 := (limf c3 w hwU hwi hwj l).1
    have hw0 : w l = 0 := by
      by_contra hne
      obtain ⟨c, hc⟩ := parallel_of_inner (m := f i) hne
        (dist hj (by rwa [one_smul]) (by rwa [neg_one_smul])) (maxFace_inner m1 m2)
        (maxFace_inner a1 b1)
      obtain ⟨c', hc'⟩ := parallel_of_inner (m := g j) hne
        (dist hi (by rwa [one_smul]) (by rwa [neg_one_smul])) (maxFace_inner m1 m3)
        (maxFace_inner a2 c2)
      apply hcr
      rw [hc, hc']
      simp only [cr, PiLp.smul_apply, smul_eq_mul]; ring
    have : u l = σ • f l + τ • g l := by
      have : u l - σ • f l - τ • g l = 0 := hw0
      rw [sub_sub] at this
      exact sub_eq_zero.1 this
    rw [this, ha l, hb l, smul_smul, smul_smul]
  · rintro ⟨σ, τ, h⟩
    have : u = σ • f + τ • g := funext fun l => by
      rw [h l, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ha l, hb l, smul_smul, smul_smul]
    rw [this]
    exact add_mem (U.smul_mem σ hf) (U.smul_mem τ hg)

theorem fourCases_of_commonMaxFaces (hc : CommonMaxFaces P U) : FourCases P U := by
  rcases Nat.lt_or_ge (Module.finrank ℝ U) 2 with h | h
  · rcases (by omega : Module.finrank ℝ U = 0 ∨ Module.finrank ℝ U = 1) with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      obtain ⟨⟨u, hu⟩, -, hspan⟩ := finrank_eq_one_iff'.1 h
      refine ⟨u, ?_, ?_, ?_⟩
      · refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hu)
        obtain ⟨c, hc⟩ := hspan ⟨v, hv⟩
        exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
      · obtain ⟨p, hp⟩ := hc u hu
        by_cases h0 : ∃ l : Fin k, True
        · obtain ⟨l, -⟩ := h0
          exact ⟨p, (hp l).1, fun l _ => hp l⟩
        · exact ⟨_, P.p_mem ⟨0, by have := P.three_le; omega⟩, fun l => (h0 ⟨l, trivial⟩).elim⟩
      · obtain ⟨p, hp⟩ := hc _ (U.neg_mem hu)
        by_cases h0 : ∃ l : Fin k, True
        · obtain ⟨l, -⟩ := h0
          exact ⟨p, (hp l).1, fun l _ => hp l⟩
        · exact ⟨_, P.p_mem ⟨0, by have := P.three_le; omega⟩, fun l => (h0 ⟨l, trivial⟩).elim⟩
  · by_cases hr : ∃ (j : Fin k), ∃ f ∈ U, ∃ g ∈ U, cr (f j) (g j) ≠ 0
    · obtain ⟨j, f, hf, g, hg, hfg⟩ := hr
      exact fourCases_of_surjective hc h hf hg hfg
    · push Not at hr
      exact fourCases_of_lines hc h hr

theorem commonMaxFaces_of_fourCases (hd : FourCases P U) : CommonMaxFaces P U := by
  intro u hu
  rcases hd with hd | ⟨-, v, hU, ⟨p, hpP, hp⟩, q, hqP, hq⟩ | ⟨-, w, hw, -, hU⟩ |
    ⟨-, X, Y, hXY, a, b, ha, hb, -, -, hU⟩
  · rw [Submodule.finrank_eq_zero.1 hd, Submodule.mem_bot] at hu
    exact ⟨_, fun l => by rw [hu]; exact maxFace_zero (P.p_mem ⟨0, by have := P.three_le; omega⟩)⟩
  · rw [hU, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rcases le_total 0 c with hc | hc
    · refine ⟨p, fun l => ?_⟩
      by_cases h : v l = 0
      · rw [Pi.smul_apply, h, smul_zero]; exact maxFace_zero hpP
      · exact maxFace_smul hc (hp l h)
    · refine ⟨q, fun l => ?_⟩
      by_cases h : v l = 0
      · rw [Pi.smul_apply, h, smul_zero]; exact maxFace_zero hqP
      · have := maxFace_smul (neg_nonneg.2 hc) (hq l h)
        rwa [smul_neg, neg_smul, neg_neg] at this
  · obtain ⟨v, hv⟩ := (hU u).1 hu
    obtain ⟨p, hp⟩ := maxFace_nonempty P v
    exact ⟨p, fun l => by rw [hv]; exact maxFace_smul (hw l) hp⟩
  · obtain ⟨σ, τ, h⟩ := (hU u).1 hu
    -- the best end of the unit interval for a coefficient
    have pick : ∀ σ : ℝ, ∃ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, σ * y ≤ σ * x := by
      intro σ
      rcases le_total 0 σ with h | h
      · exact ⟨1, by simp, fun y hy => mul_le_mul_of_nonneg_left hy.2 h⟩
      · exact ⟨0, by simp, fun y hy => mul_le_mul_of_nonpos_left hy.1 h⟩
    obtain ⟨x, hx, hx'⟩ := pick σ
    obtain ⟨y, hy, hy'⟩ := pick τ
    obtain ⟨p, hp, he⟩ := hXY.surjOn (show (x, y) ∈ _ from ⟨hx, hy⟩)
    simp only [Prod.mk.injEq] at he
    refine ⟨p, fun l => mem_maxFace.2 ⟨hp, fun z hz => ?_⟩⟩
    have hz' := hXY.mapsTo hz
    rw [h l, inner_add_left, real_inner_smul_left, real_inner_smul_left, linearPart_spec,
      linearPart_spec, he.1, he.2]
    have h1 := mul_nonneg (ha l) (sub_nonneg.2 (hx' _ hz'.1))
    have h2 := mul_nonneg (hb l) (sub_nonneg.2 (hy' _ hz'.2))
    dsimp only at h1 h2
    linarith

theorem commonMaxFaces_iff : CommonMaxFaces P U ↔ FourCases P U :=
  ⟨fourCases_of_commonMaxFaces, commonMaxFaces_of_fourCases⟩

end LinearConstraintsConnectedFibresAllDrawings
