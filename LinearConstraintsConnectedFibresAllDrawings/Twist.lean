/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Chain
public import LinearConstraintsConnectedFibresAllDrawings.Caps

/-!
# Triangulations with many differently twisted drawings

The chain is drawn in blocks of four steps, some of them fast and the others slow. Drawings with
different numbers of fast blocks put the distinguished vertices at the same prescribed points, and
their total turns differ.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology
open scoped Real

variable {P : MarkedConvexPolygon}

theorem inside_add {p q r s o : Plane} (h : Inside p q r s) :
    Inside (p + o) (q + o) (r + o) (s + o) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Inside, signedArea, PiLp.add_apply] at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem inside_sub {p q r s o : Plane} (h : Inside p q r s) :
    Inside (p - o) (q - o) (r - o) (s - o) := by
  have := inside_add (o := -o) h
  simpa only [← sub_eq_add_neg] using this

/-- Some listed point is in a maximal face. -/
theorem exists_listed (P : MarkedConvexPolygon) (u : Plane) : ∃ c, P.p c ∈ maxFace P u := by
  obtain ⟨c, -, hc⟩ := Finset.univ.exists_max_image (fun q => (inner ℝ u (P.p q) : ℝ))
    (univ_nonempty_boundary P)
  refine ⟨c, P.p_mem c, fun x hx => ?_⟩
  have h : 0 ≤ aff (-u) (-inner ℝ u (P.p c)) x := by
    refine convexHull_min ?_ (convex_aff_nonneg _ _) hx
    rintro _ ⟨q, rfl⟩
    change 0 ≤ aff _ _ _
    have := hc q (Finset.mem_univ q)
    simp only [aff, inner_neg_left]; linarith
  simp only [aff, inner_neg_left] at h; linarith

/-- Two points near `a` and near `b`, on one segment that leaves the triangle `a, b, d` through its
side `b, d`. -/
theorem exists_segment {a b d : Plane} (h : 0 < signedArea a b d) {A B : Set Plane}
    (hA : A ∈ 𝓝 a) (hB : B ∈ 𝓝 b) : ∃ y ∈ A, ∃ o ∈ B, Inside a b d y ∧ Inside a b d o ∧
      0 < cr (y - o) (b - o) ∧ cr (y - o) (d - o) < 0 := by
  let c₀ : ℝ → Plane := fun δ => (1 - δ) • b + δ • d
  let o : ℝ → Plane := fun δ => (1 - δ) • c₀ δ + δ • a
  let y : ℝ → Plane := fun δ => (1 - δ) • a + δ • c₀ δ
  have cy : Continuous y := by fun_prop
  have co : Continuous o := by fun_prop
  have ev : ∀ᶠ δ : ℝ in 𝓝 0, y δ ∈ A ∧ o δ ∈ B :=
    ((cy.tendsto 0).eventually (by simpa [y] using hA)).and
      ((co.tendsto 0).eventually (by simpa [o, c₀] using hB))
  obtain ⟨δ, ⟨h1, h2⟩, h3, h4⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have h5 : 0 < 1 - δ := by linarith
  have h6 : 0 < 1 - 2 * δ := by linarith
  have open' : ∀ x y z e : Plane, ∀ t : ℝ, t * signedArea a b d = signedArea x y z → 0 < t →
      0 < signedArea x y z := fun x y z e t ht h0 => by rw [← ht]; exact mul_pos h0 h
  refine ⟨y δ, h1, o δ, h2, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine open' _ _ _ 0 (1 - δ) ?_ h5
    simp only [y, c₀, signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine open' _ _ _ 0 (δ * (1 - δ)) ?_ (by positivity)
    simp only [y, c₀, signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine open' _ _ _ 0 (δ * δ) ?_ (by positivity)
    simp only [y, c₀, signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine open' _ _ _ 0 δ ?_ h3
    simp only [o, c₀, signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine open' _ _ _ 0 ((1 - δ) * (1 - δ)) ?_ (by positivity)
    simp only [o, c₀, signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine open' _ _ _ 0 ((1 - δ) * δ) ?_ (by positivity)
    simp only [o, c₀, signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have : cr (y δ - o δ) (b - o δ) = (1 - 2 * δ) * δ * signedArea a b d := by
      simp only [y, o, c₀, cr, signedArea, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [this]; positivity
  · have : cr (y δ - o δ) (d - o δ) = -((1 - 2 * δ) * (1 - δ) * signedArea a b d) := by
      simp only [y, o, c₀, cr, signedArea, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [this]; exact neg_neg_of_pos (by positivity)

theorem Pattern.joined_ne {V : Type} {β : Fin P.m → V} {Q : V → V → V → Prop} (H : Pattern P β Q)
    {a b : V} (h : Joined Q a b) : a ≠ b := by
  rcases h with ⟨c, h⟩ | ⟨c, h⟩
  · exact H.ne _ _ _ h
  · exact (H.ne _ _ _ h).symm

/-- **The twisted drawings.** This takes the place of the disk of Section 8 of the written proof and
of its signed change. -/
theorem exists_twisted {k : ℕ} (u : Fin k → Plane) {i j : Fin k} (hij : i ≠ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set (Fin k → Plane), IsOpen O ∧ O.Nonempty ∧
      (∀ y ∈ O, (∀ l, y l ∈ interior P.carrier) ∧ deficit P u y < ε) ∧
      ∀ N n : ℕ, 1 ≤ N → k + 4 * N ≤ n + 3 → ∃ A : AdmissiblePair P k, A.T.n = n ∧
        ∃ γ : GuidePath A i j, ∀ y ∈ O, ∃ X : ℕ → ↥(drawingSpace A.T),
          ∀ a < N, (∀ l, (X a).val (A.v l) = y l) ∧
            (a + 1 < N → totalTurn γ (X a) < totalTurn γ (X (a + 1))) := by
  classical
  choose c hc using fun l => exists_listed P (u l)
  have hk : 0 < k := Fin.pos i
  let S : Fin k → Set Plane := fun l =>
    {x | inner ℝ (u l) ((maxFace_nonempty P (u l)).choose - x) < ε / k}
  have hSo : ∀ l, IsOpen (S l) := fun l => isOpen_lt (by fun_prop) continuous_const
  have hS : ∀ l, S l ∈ 𝓝 (P.p (c l)) := fun l => (hSo l).mem_nhds (by
    change inner ℝ (u l) _ < ε / k
    rw [maxFace_inner (maxFace_nonempty P (u l)).choose_spec (hc l)]
    positivity)
  -- the apex of the cone
  obtain ⟨a, haS, ha⟩ : ∃ a ∈ S i, a ∈ interior P.carrier := by
    have h1 : P.p (c i) ∈ closure (interior P.carrier) := by
      rw [P.convex.closure_interior_eq_closure_of_nonempty_interior P.interior_nonempty]
      exact subset_closure (P.p_mem _)
    exact mem_closure_iff_nhds.1 h1 _ (hS i)
  let b := c j
  let s : Finset (Fin k) := (Finset.univ.erase i).erase j
  have hs : ∀ l, l ∈ s ↔ l ≠ j ∧ l ≠ i := fun l => by simp [s]
  have hscard : s.card + 2 = k := by
    have h2 : 1 < (Finset.univ : Finset (Fin k)).card :=
      Finset.one_lt_card.2 ⟨i, by simp, j, by simp, hij⟩
    rw [Finset.card_erase_of_mem (by simp [hij.symm]), Finset.card_erase_of_mem (by simp)]
    rw [Finset.card_univ, Fintype.card_fin] at h2 ⊢
    omega
  obtain ⟨V₀, _, β₀, Q₀, α, w, g₀, H₀, hcard₀, hΔ, hα, hg₀, hαβ, hw, hw', -⟩ :=
    exists_base c hS ha b s
  -- positions with the distinguished vertices moved
  let g : (Fin k → Plane) → V₀ → Plane := fun y v =>
    if h : ∃ l ∈ s, w l = v then y h.choose else g₀ v
  have gw : ∀ y, ∀ l ∈ s, g y (w l) = y l := by
    intro y l hl
    have h : ∃ l' ∈ s, w l' = w l := ⟨l, hl, rfl⟩
    simp only [g, dite_eq_left h]
    rw [hw _ h.choose_spec.1 _ hl h.choose_spec.2]
  have gβ : ∀ y q, g y (β₀ q) = P.p q := by
    intro y q
    have h : ¬ ∃ l ∈ s, w l = β₀ q := fun ⟨l, hl, h⟩ => (hw' l hl).1 ⟨q, h.symm⟩
    simp only [g, dite_eq_right h]; exact hg₀.bd q
  have gα : ∀ y, g y α = a := by
    intro y
    have h : ¬ ∃ l ∈ s, w l = α := fun ⟨l, hl, h⟩ => (hw' l hl).2.1 h
    simp only [g, dite_eq_right h]; exact hα
  have gc : ∀ v, Continuous fun y => g y v := by
    intro v
    by_cases h : ∃ l ∈ s, w l = v
    · simp only [g, dite_eq_left h]; exact continuous_apply _
    · simp only [g, dite_eq_right h]; exact continuous_const
  let B := P.p b
  let C := P.p (P.next b)
  have hABC : 0 < signedArea a B C := by
    have := P.area_next_pos b ha
    rwa [signedArea_rot]
  -- the open set
  let O : Set (Fin k → Plane) := {y |
    (∀ x y' z, Q₀ x y' z → 0 < signedArea (g y x) (g y y') (g y z)) ∧
    (∀ v, v ∉ range β₀ → g y v ∈ interior P.carrier) ∧ Inside a B C (y i) ∧ Inside a B C (y j) ∧
    0 < cr (y i - y j) (B - y j) ∧ cr (y i - y j) (C - y j) < 0 ∧ deficit P u y < ε}
  have hdraw : ∀ y ∈ O, Draws P β₀ Q₀ (g y) := fun y hy => ⟨gβ y, hy.1, hy.2.1⟩
  have hOo : IsOpen O := by
    have hins : ∀ l, IsOpen {y : Fin k → Plane | Inside a B C (y l)} := fun l =>
      ((isOpen_lt continuous_const (continuous_signedArea (continuous_apply l) continuous_const
        continuous_const)).inter ((isOpen_lt continuous_const (continuous_signedArea
        continuous_const (continuous_apply l) continuous_const)).inter (isOpen_lt continuous_const
        (continuous_signedArea continuous_const continuous_const (continuous_apply l)))))
    have hcr : ∀ D : Plane, Continuous fun y : Fin k → Plane => cr (y i - y j) (D - y j) := by
      intro D; unfold cr; fun_prop
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ((hins i).inter ((hins j).inter
      ((isOpen_lt continuous_const (hcr B)).inter ((isOpen_lt (hcr C) continuous_const).inter
        (isOpen_lt (continuous_deficit P u) continuous_const))))))
    · change IsOpen {y | ∀ x y' z, Q₀ x y' z → 0 < signedArea (g y x) (g y y') (g y z)}
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun y' =>
        isOpen_iInter_of_finite fun z => isOpen_iInter_of_finite fun _ =>
          isOpen_lt continuous_const (continuous_signedArea (gc x) (gc y') (gc z))
    · change IsOpen {y | ∀ v, v ∉ range β₀ → g y v ∈ interior P.carrier}
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
        isOpen_interior.preimage (gc v)
  have hOint : ∀ y ∈ O, ∀ l, y l ∈ interior P.carrier := by
    intro y hy l
    have tri : ∀ l, Inside a B C (y l) → y l ∈ interior P.carrier := fun l hl =>
      mem_interior_of_triangle P.convex (interior_subset ha) (P.p_mem _) (P.p_mem _) hABC hl.1
        hl.2.1 hl.2.2
    by_cases h1 : l = i
    · rw [h1]; exact tri i hy.2.2.1
    by_cases h2 : l = j
    · rw [h2]; exact tri j hy.2.2.2.1
    have hl : l ∈ s := (hs l).2 ⟨h2, h1⟩
    rw [← gw y l hl]
    exact hy.2.1 _ (hw' l hl).1
  -- a point of the open set
  obtain ⟨y₀, hy₀⟩ : O.Nonempty := by
    obtain ⟨yi, hyi, yj, hyj, h1, h2, h3, h4⟩ := exists_segment hABC ((hSo i).mem_nhds haS) (hS j)
    let y : Fin k → Plane := fun l => if l = i then yi else if l = j then yj else g₀ (w l)
    have yi' : y i = yi := ite_eq_left rfl
    have yj' : y j = yj := by simp only [y, ite_eq_right hij.symm, ite_true]
    have hg : g y = g₀ := by
      funext v
      by_cases h : ∃ l ∈ s, w l = v
      · obtain ⟨l, hl, rfl⟩ := h
        rw [gw y l hl]
        simp only [y, ite_eq_right ((hs l).1 hl).1, ite_eq_right ((hs l).1 hl).2]
      · simp only [g, dite_eq_right h]
    refine ⟨y, by rw [hg]; exact hg₀.area, by rw [hg]; exact hg₀.int, by rw [yi']; exact h1,
      by rw [yj']; exact h2, by rw [yi', yj']; exact h3, by rw [yi', yj']; exact h4, ?_⟩
    have hyS : ∀ l, y l ∈ S l := by
      intro l
      by_cases e1 : l = i
      · subst e1; rw [yi']; exact hyi
      by_cases e2 : l = j
      · subst e2; rw [yj']; exact hyj
      simp only [y, ite_eq_right e1, ite_eq_right e2]
      exact (hw' l ((hs l).2 ⟨e2, e1⟩)).2.2
    calc deficit P u y < ∑ _l : Fin k, ε / k :=
          Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun l _ => hyS l
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  refine ⟨O, hOo, ⟨y₀, hy₀⟩, fun y hy => ⟨hOint y hy, hy.2.2.2.2.2.2⟩, fun N n hN hn => ?_⟩
  -- the chain and the last two vertices
  set M := 4 * (N - 1) with hM
  have hΔ' : Q₀ α (β₀ b) (β₀ (P.next b)) := H₀.rot _ _ _ (H₀.rot _ _ _ hΔ)
  obtain ⟨V, _, β, Q, κ, ζ, H, hcard, hκ, hκβ, ⟨z0, z1, z2⟩, hQ, hJ, hD⟩ := exists_chain H₀ hΔ' M
  let Q1 := insertTri Q (ζ M) (ζ (M + 1)) (ζ (M + 2))
  have H1 : Pattern P (fun q => some (β q)) Q1 := H.insert hQ
  have hQ1 : Q1 (some (ζ (M + 1))) (some (ζ (M + 2))) none := (Pattern.insert_new _ _ _).2.1
  let Q2 := insertTri Q1 (some (ζ (M + 1))) (some (ζ (M + 2))) none
  have H2 : Pattern P (fun q => some (some (β q))) Q2 := H1.insert hQ1
  -- further vertices, so that there are `n` interior vertices
  obtain ⟨V₃, _, β₃, Q₃, κ₃, H₃, hcard₃, hκ₃, hκβ₃, hJ₃, -, hD₃⟩ :=
    exists_padding H2 (Pattern.insert_new (some (ζ (M + 1))) (some (ζ (M + 2))) none).1
      (n + 3 - (k + 4 * N))
  let W : Fin k → Option (Option V) := fun l =>
    if l = i then some none else if l = j then none else some (some (κ (w l)))
  have Wi : W i = some none := ite_eq_left rfl
  have Wj : W j = none := by simp only [W, ite_eq_right hij.symm, ite_true]
  have Wl : ∀ l ∈ s, W l = some (some (κ (w l))) := fun l hl => by
    simp only [W, ite_eq_right ((hs l).1 hl).1, ite_eq_right ((hs l).1 hl).2]
  have cases3 : ∀ l, l = i ∨ l = j ∨ l ∈ s := fun l => by rw [hs]; tauto
  have hWinj : Function.Injective W := by
    intro l l' h
    rcases cases3 l with rfl | rfl | hl <;> rcases cases3 l' with rfl | rfl | hl'
    · rfl
    · rw [Wi, Wj] at h; simp at h
    · rw [Wi, Wl _ hl'] at h; simp at h
    · rw [Wi, Wj] at h; simp at h
    · rfl
    · rw [Wj, Wl _ hl'] at h; simp at h
    · rw [Wi, Wl _ hl] at h; simp at h
    · rw [Wj, Wl _ hl] at h; simp at h
    · rw [Wl _ hl, Wl _ hl'] at h
      exact hw _ hl _ hl' (hκ (Option.some_injective _ (Option.some_injective _ h)))
  -- the drawings
  have drawings : ∀ y ∈ O, ∃ Z : ℕ → ℕ → Plane, ∀ a < N,
      (∃ G, Draws P (fun q => some (some (β q))) Q2 G ∧
      (∀ l, G (W l) = y l) ∧ ∀ h ≤ M + 2, G (some (some (ζ h))) = Z a h + y j) ∧
      turnSum (Z a) M + signedAngle (Z a (M + 2)) (y i - y j) =
        2 * π * (N - 1 + a : ℕ) - signedAngle (y i - y j) (C - y j) := by
    intro y hy
    have k1 := inside_sub (o := y j) hy.2.2.1
    have k2 := inside_sub (o := y j) hy.2.2.2.1
    rw [sub_self] at k2
    obtain ⟨Z, hZ⟩ := exists_spirals (e := y i - y j) ⟨k2, k1⟩ hy.2.2.2.2.2.1 hy.2.2.2.2.1 N
    refine ⟨Z, fun a' ha' => ?_⟩
    obtain ⟨⟨h0, h1, h2⟩, h3, ⟨h4, h5⟩, h6⟩ := hZ a' ha'
    refine ⟨?_, h6⟩
    obtain ⟨G, hG1, hG2, hG3⟩ := hD (g y) (fun h => Z a' h + y j) (hdraw y hy)
      ⟨by rw [h0, gα]; simp, by rw [h1, gβ]; simp [B], by rw [h2, gβ]; simp [C]⟩
      fun h => inside_add (h3 h)
    have i1 : Inside (G (ζ M)) (G (ζ (M + 1))) (G (ζ (M + 2))) (y i) := by
      rw [hG3 M (by omega), hG3 (M + 1) (by omega), hG3 (M + 2) (by omega)]
      simpa using inside_add (o := y j) h4
    have D1 := H.insert_draws hG1 i1
    have i2 : Inside (G (ζ (M + 1))) (G (ζ (M + 2))) (y i) (y j) := by
      rw [hG3 (M + 1) (by omega), hG3 (M + 2) (by omega)]
      simpa using inside_add (o := y j) h5
    have D2 := H1.insert_draws (p := some (ζ (M + 1))) (q := some (ζ (M + 2))) (r := none) D1 i2
    refine ⟨_, D2, fun l => ?_, fun h hh => hG3 h hh⟩
    rcases cases3 l with rfl | rfl | hl
    · rw [Wi]; rfl
    · rw [Wj]; rfl
    · rw [Wl _ hl]
      exact (hG2 _).trans (gw y l hl)
  obtain ⟨Z₀, hZ₀⟩ := drawings y₀ hy₀
  obtain ⟨⟨G₀, hG₀, -⟩, -⟩ := hZ₀ 0 (by omega)
  obtain ⟨G₁, hG₁, -⟩ := hD₃ G₀ hG₀
  have hcard2 : Fintype.card V₃ = P.m + n := by
    rw [hcard₃, Fintype.card_option, Fintype.card_option, hcard, hcard₀]; omega
  obtain ⟨A, e, hAn, he, heβ, heW, heJ, hdr⟩ := H₃.exists_admissible hcard2 (hκ₃.comp hWinj) (by
    rintro l ⟨q, hq⟩
    replace hq := hκ₃ ((hκβ₃ q).trans hq)
    rcases cases3 l with rfl | rfl | hl
    · rw [Wi] at hq; simp at hq
    · rw [Wj] at hq; simp at hq
    · rw [Wl _ hl] at hq
      have := Option.some_injective _ (Option.some_injective _ hq)
      rw [← hκβ] at this
      exact (hw' l hl).1 ⟨q, hκ this⟩) hG₁
  -- the guide path
  let γv : ℕ → Option (Option V) := fun h => if h ≤ M then some (some (ζ (h + 2))) else some none
  have γ1 : ∀ h ≤ M, γv h = some (some (ζ (h + 2))) := fun h hh => ite_eq_left hh
  have γ2 : γv (M + 1) = some none := ite_eq_right (by omega)
  have γJ : ∀ h < M + 1, Joined Q2 (γv h) (γv (h + 1)) := by
    intro h hh
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hlt | rfl
    · rw [γ1 h (by omega), γ1 (h + 1) (by omega)]
      exact H1.insert_joined (H.insert_joined (hJ h hlt))
    · rw [γ1 _ le_rfl, γ2]
      exact H1.insert_joined (Or.inr ⟨_, H1.rot _ _ _ (H1.rot _ _ _
        (Pattern.insert_new (Q := Q) (ζ M) (ζ (M + 1)) (ζ (M + 2))).2.2)⟩)
  let γ : GuidePath A i j :=
    { M := M + 1
      one_le := by omega
      g := fun h => e (κ₃ (γv h))
      step_ne := fun q hq => H2.joined_ne (γJ q q.2) (hκ₃ (he hq))
      step_edge := fun q => heJ _ _ (hJ₃ _ _ (γJ q q.2))
      start := P.next b
      g_zero := by
        change e (κ₃ (γv 0)) = _
        rw [γ1 0 (by omega), z2, hκβ, hκβ₃ (P.next b)]; exact heβ _
      g_last := by
        change e (κ₃ (γv (M + 1))) = _
        rw [γ2, ← Wi]; exact heW i
      avoids := fun q hq => by
        rw [← heW, Function.comp_apply, Wj] at hq
        have := hκ₃ (he hq)
        simp only [γv] at this
        split_ifs at this }
  refine ⟨A, hAn, γ, fun y hy => ?_⟩
  obtain ⟨Z, hZ⟩ := drawings y hy
  have key : ∀ a' : ℕ, ∃ x : ↥(drawingSpace A.T), a' < N → (∀ l, x.val (A.v l) = y l) ∧
      totalTurn γ x = turnSum (Z a') M + signedAngle (Z a' (M + 2)) (y i - y j) := by
    intro a'
    by_cases ha' : a' < N
    swap
    · obtain ⟨x, hx, -⟩ := hdr G₁ hG₁
      exact ⟨⟨x, hx⟩, fun h => absurd h ha'⟩
    obtain ⟨⟨G, hG, hG1, hG2⟩, -⟩ := hZ a' ha'
    obtain ⟨G', hG', hGκ⟩ := hD₃ G hG
    obtain ⟨x, hx, hxG'⟩ := hdr G' hG'
    have hxG : ∀ v, vertexPosition A.T x (e (κ₃ v)) = G v := fun v => (hxG' _).trans (hGκ v)
    have hxv : ∀ l, x (A.v l) = y l := fun l => by
      have := hxG (W l)
      rw [← Function.comp_apply (f := κ₃) (g := W), heW, hG1] at this; exact this
    refine ⟨⟨x, hx⟩, fun _ => ⟨hxv, ?_⟩⟩
    have hpos : ∀ h ≤ M,
        vertexPosition A.T x (e (κ₃ (γv h))) - x (A.v j) = Z a' (h + 2) := fun h hh => by
      rw [hxG, γ1 h hh, hG2 _ (by omega), hxv, add_sub_cancel_right]
    have hlast : vertexPosition A.T x (e (κ₃ (γv (M + 1)))) - x (A.v j) = y i - y j := by
      rw [hxG, γ2, ← Wi, hG1, hxv]
    change ∑ q : Fin (M + 1), signedAngle
      (vertexPosition A.T x (e (κ₃ (γv q.val))) - x (A.v j))
      (vertexPosition A.T x (e (κ₃ (γv (q.val + 1)))) - x (A.v j)) = _
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hlast, hpos M le_rfl, turnSum, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hpos q (by omega), hpos (q + 1) (by omega)]
  choose X hX using key
  refine ⟨X, fun a' ha' => ⟨(hX a' ha').1, fun h => ?_⟩⟩
  rw [(hX a' ha').2, (hX _ h).2, (hZ a' ha').2, (hZ _ h).2]
  have hπ := Real.pi_pos
  push_cast
  linarith

end LinearConstraintsConnectedFibresAllDrawings
