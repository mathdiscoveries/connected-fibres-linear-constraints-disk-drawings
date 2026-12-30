/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Insert

/-!
# The base triangulation and the inserted chains

The distinguished vertices other than `v_i` and `v_j` are inserted near listed boundary points,
away from one chosen triangle. Then a chain of vertices is inserted into that triangle. Any number
of further vertices can be inserted at the end.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

variable {P : MarkedConvexPolygon}

/-- Inserting a chain of `m` vertices, each into the triangle of the three vertices before it. The
chain replaces the rings of Section 8 of the written proof. -/
theorem exists_chain {V₀ : Type} [Fintype V₀] {β₀ : Fin P.m → V₀} {Q₀ : V₀ → V₀ → V₀ → Prop}
    (H₀ : Pattern P β₀ Q₀) {p q r : V₀} (h : Q₀ p q r) (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (β : Fin P.m → V) (Q : V → V → V → Prop) (κ : V₀ → V)
      (ζ : ℕ → V), Pattern P β Q ∧ Fintype.card V = Fintype.card V₀ + m ∧
      Function.Injective κ ∧ (∀ q, κ (β₀ q) = β q) ∧ (ζ 0 = κ p ∧ ζ 1 = κ q ∧ ζ 2 = κ r) ∧
      Q (ζ m) (ζ (m + 1)) (ζ (m + 2)) ∧ (∀ h < m, Joined Q (ζ (h + 2)) (ζ (h + 3))) ∧
      ∀ (g₀ : V₀ → Plane) (z : ℕ → Plane), Draws P β₀ Q₀ g₀ →
        (z 0 = g₀ p ∧ z 1 = g₀ q ∧ z 2 = g₀ r) →
        (∀ h, Inside (z h) (z (h + 1)) (z (h + 2)) (z (h + 3))) →
        ∃ g, Draws P β Q g ∧ (∀ v, g (κ v) = g₀ v) ∧ ∀ h ≤ m + 2, g (ζ h) = z h := by
  induction m with
  | zero =>
    refine ⟨V₀, inferInstance, β₀, Q₀, id, fun h => if h = 0 then p else if h = 1 then q else r, H₀,
      rfl, Function.injective_id, fun _ => rfl, ⟨rfl, rfl, rfl⟩, h, fun h hh => by omega,
      fun g₀ z hg hz _ => ⟨g₀, hg, fun _ => rfl, fun h hh => ?_⟩⟩
    have : h ≤ 2 := by omega
    interval_cases h
    · exact hz.1.symm
    · exact hz.2.1.symm
    · exact hz.2.2.symm
  | succ m ih =>
    obtain ⟨V, _, β, Q, κ, ζ, H, hc, hκ, hκβ, ⟨h0, h1, h2⟩, hQ, hJ, hD⟩ := ih
    let ζ' : ℕ → Option V := fun h => if h = m + 3 then none else some (ζ h)
    have e1 : ∀ h, h ≠ m + 3 → ζ' h = some (ζ h) := fun h hh => ite_eq_right hh
    have e2 : ζ' (m + 3) = none := ite_eq_left rfl
    refine ⟨Option V, inferInstance, fun q => some (β q), insertTri Q (ζ m) (ζ (m + 1)) (ζ (m + 2)),
      fun v => some (κ v), ζ', H.insert hQ, by rw [Fintype.card_option, hc]; ring,
      fun a b hab => hκ (Option.some_injective _ hab), fun q => congrArg some (hκβ q),
      ⟨by rw [e1 0 (by omega), h0], by rw [e1 1 (by omega), h1], by rw [e1 2 (by omega), h2]⟩,
      ?_, fun h hh => ?_, fun g₀ z hg hz hI => ?_⟩
    · rw [e1 (m + 1) (by omega), show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl,
        e1 (m + 2) (by omega), e2]
      exact (Pattern.insert_new _ _ _).2.1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hlt | rfl
      · rw [e1 (h + 2) (by omega), e1 (h + 3) (by omega)]
        exact H.insert_joined (hJ h hlt)
      · rw [e1 (h + 2) (by omega), e2]
        exact Or.inr ⟨_, (H.insert hQ).rot _ _ _ ((H.insert hQ).rot _ _ _
          (Pattern.insert_new (Q := Q) (ζ h) (ζ (h + 1)) (ζ (h + 2))).2.2)⟩
    · obtain ⟨g, hg1, hg2, hg3⟩ := hD g₀ z hg hz hI
      refine ⟨fun v => v.elim (z (m + 3)) g, H.insert_draws hg1 ?_, hg2, fun h hh => ?_⟩
      · rw [hg3 m (by omega), hg3 (m + 1) (by omega), hg3 (m + 2) (by omega)]
        exact hI m
      · by_cases hm : h = m + 3
        · rw [hm, e2]; rfl
        · rw [e1 h hm]; exact hg3 h (by omega)

/-- There are points of an open triangle near its first corner. -/
theorem exists_inside_near {p q r : Plane} (h : 0 < signedArea p q r) {N : Set Plane}
    (hN : N ∈ 𝓝 p) : ∃ z ∈ N, Inside p q r z := by
  have hc : Continuous fun δ : ℝ => p + δ • ((q - p) + (r - p)) := by fun_prop
  have ev : ∀ᶠ δ : ℝ in 𝓝 0, p + δ • ((q - p) + (r - p)) ∈ N :=
    (hc.tendsto 0).eventually (by simpa using hN)
  obtain ⟨δ, h1, h2, h3⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨_, h1, ?_, ?_, ?_⟩
  · have : signedArea (p + δ • ((q - p) + (r - p))) q r = (1 - 2 * δ) * signedArea p q r := by
      simp only [signedArea, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos (by linarith) h
  · have : signedArea p (p + δ • ((q - p) + (r - p))) r = δ * signedArea p q r := by
      simp only [signedArea, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos h2 h
  · have : signedArea p q (p + δ • ((q - p) + (r - p))) = δ * signedArea p q r := by
      simp only [signedArea, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos h2 h

/-- Any number `d` of further vertices can be inserted. All drawings of the old triangulation
extend. -/
theorem exists_padding {V : Type} [Fintype V] {β : Fin P.m → V} {Q : V → V → V → Prop}
    (H : Pattern P β Q) {p q r : V} (h : Q p q r) (d : ℕ) :
    ∃ (V' : Type) (_ : Fintype V') (β' : Fin P.m → V') (Q' : V' → V' → V' → Prop) (κ : V → V'),
      Pattern P β' Q' ∧ Fintype.card V' = Fintype.card V + d ∧ Function.Injective κ ∧
      (∀ q, κ (β q) = β' q) ∧ (∀ a b, Joined Q a b → Joined Q' (κ a) (κ b)) ∧
      (∃ a b c, Q' a b c) ∧
      ∀ g, Draws P β Q g → ∃ g', Draws P β' Q' g' ∧ ∀ v, g' (κ v) = g v := by
  induction d with
  | zero =>
    exact ⟨V, inferInstance, β, Q, id, H, rfl, Function.injective_id, fun _ => rfl,
      fun _ _ h => h, ⟨p, q, r, h⟩, fun g hg => ⟨g, hg, fun _ => rfl⟩⟩
  | succ d ih =>
    obtain ⟨V', _, β', Q', κ, H', hc, hκ, hκβ, hJ, ⟨a, b, c, habc⟩, hD⟩ := ih
    refine ⟨Option V', inferInstance, fun q => some (β' q), insertTri Q' a b c,
      fun v => some (κ v), H'.insert habc, by rw [Fintype.card_option, hc]; ring,
      fun x y hxy => hκ (Option.some_injective _ hxy), fun q => congrArg some (hκβ q),
      fun x y hxy => H'.insert_joined (hJ x y hxy),
      ⟨_, _, _, (Pattern.insert_new a b c).1⟩, fun g hg => ?_⟩
    obtain ⟨g', hg', hgκ⟩ := hD g hg
    obtain ⟨z, -, hz⟩ := exists_inside_near (hg'.area _ _ _ habc) Filter.univ_mem
    exact ⟨_, H'.insert_draws hg' hz, hgκ⟩

/-- The cone over the boundary from `a`, with one more vertex for each `l` in `s`, drawn near the
listed point `c l` and outside the triangle over the edge at `b`. -/
theorem exists_base {k : ℕ} (c : Fin k → Fin P.m) {N : Fin k → Set Plane}
    (hN : ∀ l, N l ∈ 𝓝 (P.p (c l))) {a : Plane} (ha : a ∈ interior P.carrier) (b : Fin P.m)
    (s : Finset (Fin k)) :
    ∃ (V : Type) (_ : Fintype V) (β : Fin P.m → V) (Q : V → V → V → Prop) (α : V)
      (w : Fin k → V) (g : V → Plane), Pattern P β Q ∧ Fintype.card V = P.m + 1 + s.card ∧
      Q (β b) (β (P.next b)) α ∧ g α = a ∧ Draws P β Q g ∧ α ∉ range β ∧
      (∀ l ∈ s, ∀ l' ∈ s, w l = w l' → l = l') ∧
      (∀ l ∈ s, w l ∉ range β ∧ w l ≠ α ∧ g (w l) ∈ N l) ∧
      ∀ q, ∃ x y, Q (β q) x y ∧ ¬ Edges (β b) (β (P.next b)) α (β q) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Option (Fin P.m), inferInstance, some, coneTri P, none, fun _ => none,
      fun v => v.elim a P.p, cone_pattern P, by simp, rfl, rfl, cone_draws ha, by simp, by simp,
      by simp, fun q => ?_⟩
    by_cases hq : q = b
    · refine ⟨none, some (P.prev q), (P.next_prev q).symm, ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · simp at h
      · rw [hq] at h; exact P.next_ne b (Option.some_injective _ h).symm
      · simp at h
    · refine ⟨some (P.next q), none, rfl, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · exact hq (Option.some_injective _ h)
      · simp at h
      · simp at h
  | insert l s hl ih =>
    obtain ⟨V, _, β, Q, α, w, g, H, hcard, hΔ, hα, hg, hαβ, hw, hw', hF⟩ := ih
    obtain ⟨x, y, hQ, hE⟩ := hF (c l)
    obtain ⟨z, hz, hin⟩ := exists_inside_near (hg.area _ _ _ hQ) (N := N l)
      (by rw [hg.bd]; exact hN l)
    have keep : ¬ Edges (β (c l)) x y (β b) (β (P.next b)) := by
      intro h
      apply hE
      have h1 := H.edges_rot hQ hΔ h
      have h2 := H.edges_rot hQ (H.rot _ _ _ hΔ) h1
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1.symm, e2.symm⟩
      · refine Or.inr (Or.inr ⟨?_, e1.symm⟩)
        exact H.unique _ _ _ _ (H.rot _ _ _ hQ) (by rw [← e1, ← e2]; exact hΔ)
      · refine Or.inr (Or.inl ⟨e2.symm, ?_⟩)
        exact H.unique _ _ _ _ (H.rot _ _ _ (H.rot _ _ _ hQ)) (by rw [← e1, ← e2]; exact hΔ)
    refine ⟨Option V, inferInstance, fun q => some (β q), insertTri Q (β (c l)) x y, some α,
      fun l' => if l' = l then none else some (w l'), fun v => v.elim z g, H.insert hQ,
      by rw [Fintype.card_option, hcard, Finset.card_insert_of_notMem hl]; ring, ⟨hΔ, keep⟩, hα,
      H.insert_draws hg hin, ?_, ?_, ?_, fun q => ?_⟩
    · rintro ⟨q, hq⟩; exact hαβ ⟨q, Option.some_injective _ hq⟩
    · intro l₁ h₁ l₂ h₂ he
      have k1 : l₁ ≠ l → l₁ ∈ s := fun h => (Finset.mem_insert.1 h₁).resolve_left h
      have k2 : l₂ ≠ l → l₂ ∈ s := fun h => (Finset.mem_insert.1 h₂).resolve_left h
      by_cases e1 : l₁ = l <;> by_cases e2 : l₂ = l <;>
        simp only [e1, e2, ite_true, ite_false] at he ⊢
      · simp at he
      · simp at he
      · exact hw _ (k1 e1) _ (k2 e2) (Option.some_injective _ he)
    · intro l₁ h₁
      by_cases e1 : l₁ = l
      · subst e1
        simp only [ite_true]
        exact ⟨by simp, by simp, hz⟩
      · obtain ⟨h1, h2, h3⟩ := hw' l₁ ((Finset.mem_insert.1 h₁).resolve_left e1)
        simp only [e1, ite_false]
        exact ⟨fun ⟨q, hq⟩ => h1 ⟨q, Option.some_injective _ hq⟩,
          fun h => h2 (Option.some_injective _ h), h3⟩
    · obtain ⟨x', y', h1, h2⟩ := hF q
      have h3 : ¬ Edges (some (β b)) (some (β (P.next b))) (some α) (some (β q)) (some x') := by
        simpa only [Edges, Option.some_inj] using h2
      by_cases hE' : Edges (β (c l)) x y (β q) x'
      · exact ⟨some x', none, hE', h3⟩
      · exact ⟨some x', some y', ⟨h1, hE'⟩, h3⟩

end LinearConstraintsConnectedFibresAllDrawings
