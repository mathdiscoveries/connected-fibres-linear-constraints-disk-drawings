/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LinearConstraintsConnectedFibresAllDrawings.Retarget
public import LinearConstraintsConnectedFibresAllDrawings.Embed

/-!
# Fibres of the constraint maps under condition (d)

Paths in the drawing space and a retargeting map give the fibration, the section and the deformation
retractions. They also show that the preimage of a convex set is empty or contractible.
-/

@[expose] public section

noncomputable section

namespace LinearConstraintsConnectedFibresAllDrawings

open Set Topology

/-! ### The abstract argument -/

section Abstract

/-- Paths `K` between any two points, and a map `R` that moves a point to a prescribed value of `E`
and leaves it where it is when it already has that value. -/
structure Retargeting {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (E : X → Z)
    (B : Set Z) where
  /-- The paths. -/
  K : X × X × unitInterval → X
  /-- The retargeting map. -/
  R : X × ↥B → X
  /-- A base point. -/
  base : X
  contE : Continuous E
  contK : Continuous K
  contR : Continuous R
  K_zero : ∀ x y, K (x, y, 0) = x
  K_one : ∀ x y, K (x, y, 1) = y
  K_self : ∀ x t, K (x, x, t) = x
  mem : ∀ x, E x ∈ B
  E_R : ∀ x z, E (R (x, z)) = z.val
  R_E : ∀ x z, z.val = E x → R (x, z) = x

namespace Retargeting

theorem fibration.{u₁, u₂, u₃} {X : Type u₁} {Z : Type u₂} [TopologicalSpace X]
    [TopologicalSpace Z] {E : X → Z} {B : Set Z} (r : Retargeting E B) :
    IsHurewiczFibrationOnto.{u₁, u₂, u₃} E B := by
  refine ⟨r.contE, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩; exact r.mem x
    · exact fun hz => ⟨r.R (r.base, ⟨z, hz⟩), r.E_R _ _⟩
  · intro Y _ F g hF hFB hg h0
    refine ⟨fun p => r.R (g p.1, ⟨F p, hFB p⟩), ?_, fun y => ?_, fun p => r.E_R _ _⟩
    · exact r.contR.comp ((hg.comp continuous_fst).prodMk (hF.subtype_mk _))
    · exact r.R_E _ _ (h0 y).symm

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {E : X → Z} {B : Set Z}
  (r : Retargeting E B)

/-- The section through the base point. -/
def sec (z : ↥B) : X := r.R (r.base, z)

theorem continuous_sec : Continuous r.sec := r.contR.comp (by fun_prop)

theorem E_sec (z : ↥B) : E (r.sec z) = z.val := r.E_R _ _

/-- The deformation onto the section. -/
def defo (p : X × unitInterval) : X :=
  r.R (r.K (p.1, r.sec ⟨E p.1, r.mem p.1⟩, p.2), ⟨E p.1, r.mem p.1⟩)

theorem continuous_defo : Continuous r.defo := by
  have h1 : Continuous fun p : X × unitInterval => (⟨E p.1, r.mem p.1⟩ : ↥B) :=
    (r.contE.comp continuous_fst).subtype_mk _
  exact r.contR.comp ((r.contK.comp (continuous_fst.prodMk ((r.continuous_sec.comp h1).prodMk
    continuous_snd))).prodMk h1)

theorem E_defo (x : X) (t : unitInterval) : E (r.defo (x, t)) = E x := r.E_R _ _

theorem defo_zero (x : X) : r.defo (x, 0) = x := by
  simp only [defo, r.K_zero]; exact r.R_E _ _ rfl

theorem defo_one (x : X) : r.defo (x, 1) = r.sec ⟨E x, r.mem x⟩ := by
  simp only [defo, r.K_one]; exact r.R_E _ _ (r.E_sec _).symm

theorem defo_sec (z : ↥B) (t : unitInterval) : r.defo (r.sec z, t) = r.sec z := by
  have : (⟨E (r.sec z), r.mem (r.sec z)⟩ : ↥B) = z := Subtype.ext (r.E_sec z)
  simp only [defo, this, r.K_self]
  exact r.R_E _ _ (r.E_sec z).symm

theorem isSDR : IsStrongDeformationRetraction (range r.sec) r.defo :=
  ⟨r.continuous_defo, r.defo_zero, fun x => ⟨_, (r.defo_one x).symm⟩, by
    rintro _ ⟨z, rfl⟩ t; exact r.defo_sec z t⟩

theorem exists_SDR_preimage (S : Set ↥B) :
    ∃ H : ↥(E ⁻¹' (Subtype.val '' S)) × unitInterval → ↥(E ⁻¹' (Subtype.val '' S)),
      IsStrongDeformationRetraction {x | x.val ∈ r.sec '' S} H := by
  have hmem : ∀ p : ↥(E ⁻¹' (Subtype.val '' S)) × unitInterval,
      r.defo (p.1.val, p.2) ∈ E ⁻¹' (Subtype.val '' S) := by
    rintro ⟨x, t⟩
    change E (r.defo (x.val, t)) ∈ Subtype.val '' S
    rw [r.E_defo]; exact x.2
  refine ⟨fun p => ⟨r.defo (p.1.val, p.2), hmem p⟩, ?_, fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · exact (r.continuous_defo.comp (by fun_prop)).subtype_mk _
  · exact Subtype.ext (r.defo_zero _)
  · obtain ⟨z, hz, hzx⟩ := x.2
    refine ⟨z, hz, ?_⟩
    change _ = r.defo (x.val, 1)
    rw [r.defo_one]
    congr 1
    exact Subtype.ext hzx
  · obtain ⟨z, -, hz⟩ := hx
    apply Subtype.ext
    change r.defo (x.val, t) = x.val
    rw [← hz]; exact r.defo_sec z t

end Retargeting

/-- Condition (a) for one map. In a nonempty preimage, the path `K` from `x` to a fixed point `x₀`
is retargeted along the straight segment from `E x` to `E x₀` in `B ∩ C`. -/
theorem Retargeting.contractible {X Z : Type*} [TopologicalSpace X] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] {E : X → Z} {B : Set Z}
    (r : Retargeting E B) (hB : Convex ℝ B) {C : Set Z} (hC : Convex ℝ C) :
    E ⁻¹' C = ∅ ∨ ContractibleSpace ↥(E ⁻¹' C) := by
  rcases (E ⁻¹' C).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · exact Or.inl h
  right
  have hz : ∀ p : ↥(E ⁻¹' C) × unitInterval,
      (1 - (p.2 : ℝ)) • E p.1.val + (p.2 : ℝ) • E x₀ ∈ B ∩ C := fun p =>
    (hB.inter hC) ⟨r.mem _, p.1.2⟩ ⟨r.mem _, hx₀⟩ (by linarith [p.2.2.2]) p.2.2.1 (by ring)
  let H : ↥(E ⁻¹' C) × unitInterval → ↥(E ⁻¹' C) := fun p =>
    ⟨r.R (r.K (p.1.val, x₀, p.2), ⟨_, (hz p).1⟩), by
      change E _ ∈ C
      rw [r.E_R]; exact (hz p).2⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk (r.contR.comp ((r.contK.comp (by fun_prop)).prodMk
      (Continuous.subtype_mk ?_ _))) _
    have h1 : Continuous fun p : ↥(E ⁻¹' C) × unitInterval => E p.1.val :=
      r.contE.comp (by fun_prop)
    exact ((continuous_const.sub (by fun_prop)).smul h1).add
      ((by fun_prop : Continuous fun p : ↥(E ⁻¹' C) × unitInterval => (p.2 : ℝ)).smul
        continuous_const)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨x₀, hx₀⟩, ⟨⟨⟨fun p => H (p.2, p.1), hH.comp continuous_swap⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · apply Subtype.ext
    simp only [H, r.K_zero]
    exact r.R_E _ _ (by simp)
  · apply Subtype.ext
    simp only [H, r.K_one]
    exact r.R_E _ _ (by simp)

end Abstract

/-! ### Drawing spaces -/

variable {P : MarkedConvexPolygon} {T : TriangulatedDisk P}

section

variable (hN : NoDividingEdge T) (hn : 0 < T.n)
include hN hn

/-- Boundary weights turn a walk into another drawing. -/
theorem wmean_mem_drawingSpace {q : Weights T} (hq : IsWalk q) {t : Fin P.m → ℝ}
    (ht : ∀ b, 0 < t b) : (fun i => wmean P (hit q i) t) ∈ drawingSpace T := by
  obtain ⟨r, hr, h⟩ := exists_walk_tilt hN hn hq ht
  have : (fun i => wmean P (hit q i) t) = harmonicPos r := funext fun i => (h i).symm
  rw [this]
  exact harmonicPos_mem_drawingSpace hN hn hr

theorem wmean_one {q : Weights T} (hq : IsWalk q) (i : Fin T.n) :
    wmean P (hit q i) (fun _ => 1) = harmonicPos q i := by
  simp only [wmean, mul_one, hit_sum hN hn hq i, inv_one, one_smul, harmonicPos]

/-- Paths in the drawing space that start at `x`, end at `y`, and are constant for `x = y`. -/
theorem exists_paths : ∃ K : ↥(drawingSpace T) × ↥(drawingSpace T) × unitInterval →
    ↥(drawingSpace T), Continuous K ∧ (∀ x y, K (x, y, 0) = x) ∧ (∀ x y, K (x, y, 1) = y) ∧
      ∀ x t, K (x, x, t) = x := by
  obtain ⟨q, hqc, hq, hqx⟩ := exists_weights hN hn
  let r : ↥(drawingSpace T) × ↥(drawingSpace T) × unitInterval → Weights T := fun p =>
    (1 - (p.2.2 : ℝ)) • q p.1 + (p.2.2 : ℝ) • q p.2.1
  have hr : ∀ p, IsWalk (r p) := fun p =>
    convex_isWalk (hq p.1) (hq p.2.1) (by linarith [p.2.2.2.2]) p.2.2.2.1 (by ring)
  have hrc : Continuous r := by
    have h1 : Continuous fun p : ↥(drawingSpace T) × ↥(drawingSpace T) × unitInterval =>
      (p.2.2 : ℝ) := by fun_prop
    exact ((continuous_const.sub h1).smul (hqc.comp continuous_fst)).add
      (h1.smul (hqc.comp (continuous_fst.comp continuous_snd)))
  refine ⟨fun p => ⟨harmonicPos (r p), harmonicPos_mem_drawingSpace hN hn (hr p)⟩,
    (continuous_harmonicPos hN hn hrc hr).subtype_mk _, fun x y => ?_, fun x y => ?_, fun x t => ?_⟩
  · apply Subtype.ext
    rw [← hqx x]; congr 1; simp [r]
  · apply Subtype.ext
    rw [← hqx y]; congr 1; simp [r]
  · apply Subtype.ext
    rw [← hqx x]; congr 1
    simp only [r, ← add_smul, sub_add_cancel, one_smul, hqx x]

theorem continuous_wmean_family {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {q : X → Weights T} (hqc : Continuous q) (hq : ∀ x, IsWalk (q x)) {t : X × Z → Fin P.m → ℝ}
    (tc : Continuous t) (t0 : ∀ p b, 0 < t p b) :
    Continuous fun p : X × Z => fun i => wmean P (hit (q p.1) i) (t p) := by
  have h1 : ∀ i b, Continuous fun p : X × Z => hit (q p.1) i b := fun i b =>
    (continuous_hit hN hn hqc hq i b).comp continuous_fst
  refine continuous_pi fun i => ?_
  exact continuous_wmean (Z := X × Z) (h := fun i p => hit (q p.1) i)
    (fun i => continuous_pi (h1 i)) (fun i p b => hit_pos hN hn (hq p.1) i b) tc t0 i

/-- A continuous solution of the constraints by boundary weights gives a retargeting. -/
theorem retargeting_of_weights {Z : Type} [TopologicalSpace Z] {E : ↥(drawingSpace T) → Z}
    {B : Set Z} (hE : Continuous E) (hEB : ∀ x, E x ∈ B)
    (ht : ∀ q : ↥(drawingSpace T) → Weights T, Continuous q → (∀ x, IsWalk (q x)) →
      (∀ x, harmonicPos (q x) = x.val) →
      ∃ t : ↥(drawingSpace T) × ↥B → Fin P.m → ℝ, Continuous t ∧ (∀ p b, 0 < t p b) ∧
        (∀ p (x : ↥(drawingSpace T)), x.val = (fun i => wmean P (hit (q p.1) i) (t p)) →
          E x = p.2.val) ∧
        ∀ p, p.2.val = E p.1 → t p = fun _ => 1) : Nonempty (Retargeting E B) := by
  obtain ⟨K, hK, K0, K1, Ks⟩ := exists_paths hN hn
  obtain ⟨x₀, hx₀⟩ := drawingSpace_nonempty hN hn
  obtain ⟨q, hqc, hq, hqx⟩ := exists_weights hN hn
  obtain ⟨t, tc, t0, h1, h2⟩ := ht q hqc hq hqx
  have hh0 : ∀ i, Continuous fun x : ↥(drawingSpace T) => hit (q x) i := fun i =>
    continuous_pi fun b => continuous_hit hN hn hqc hq i b
  have hhc : ∀ i, Continuous fun p : ↥(drawingSpace T) × ↥B => hit (q p.1) i := fun i =>
    (hh0 i).comp continuous_fst
  have hm : ∀ p, (fun i => wmean P (hit (q p.1) i) (t p)) ∈ drawingSpace T := fun p =>
    wmean_mem_drawingSpace hN hn (hq p.1) (t0 p)
  have hRc : Continuous fun p => (⟨_, hm p⟩ : ↥(drawingSpace T)) :=
    Continuous.subtype_mk (continuous_wmean_family hN hn hqc hq tc t0) _
  exact ⟨{
    K := K
    R := fun p => ⟨_, hm p⟩
    base := ⟨x₀, hx₀⟩
    contE := hE
    contK := hK
    contR := hRc
    K_zero := K0
    K_one := K1
    K_self := Ks
    mem := hEB
    E_R := fun x z => h1 (x, z) _ rfl
    R_E := fun x z hz => by
      apply Subtype.ext
      funext i
      simp only [h2 (x, z) hz]
      rw [wmean_one hN hn (hq x), hqx] }⟩

end

theorem continuous_constraintMap {k s : ℕ} (A : AdmissiblePair P k)
    (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) : Continuous (constraintMap A L) := by
  have : Continuous L := L.continuous_of_finiteDimensional
  exact this.comp (continuous_pi fun l => (continuous_apply (A.v l)).comp continuous_subtype_val)

theorem constraintMap_mem {k s : ℕ} (A : AdmissiblePair P k)
    (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) (x : ↥(drawingSpace A.T)) :
    constraintMap A L x ∈ constraintBase P L :=
  ⟨_, fun l => x.2.1 (A.v l), rfl⟩

theorem convex_constraintBase (P : MarkedConvexPolygon) {k s : ℕ}
    (L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)) : Convex ℝ (constraintBase P L) := by
  have : Convex ℝ {z : Fin k → Plane | ∀ l, z l ∈ interior P.carrier} := by
    intro x hx y hy a b ha hb hab l
    exact P.convex.interior (hx l) (hy l) ha hb hab
  exact this.linear_image L

theorem AdmissiblePair.n_pos {k : ℕ} (hk : 1 ≤ k) (A : AdmissiblePair P k) : 0 < A.T.n :=
  Fin.pos (A.v ⟨0, hk⟩)

/-- Condition (d) gives a retargeting for every admissible pair. -/
theorem exists_retargeting {k s : ℕ} (hk : 1 ≤ k) {L : (Fin k → Plane) →ₗ[ℝ] (Fin s → ℝ)}
    (hd : FourCases P (rowSpace L)) (A : AdmissiblePair P k) :
    Nonempty (Retargeting (constraintMap A L) (constraintBase P L)) := by
  have hn := A.n_pos hk
  refine retargeting_of_weights A.noDividingEdge hn (continuous_constraintMap A L)
    (constraintMap_mem A L) fun q hqc hq hqx => ?_
  obtain ⟨t, tc, t0, h1, h2⟩ := exists_retarget hd
    (Z := ↥(drawingSpace A.T) × ↥(constraintBase P L)) (h := fun l p => hit (q p.1) (A.v l))
    (fun l => continuous_pi fun b => continuous_hit A.noDividingEdge hn (hqc.comp continuous_fst)
      (fun p => hq p.1) _ b) (fun l p b => hit_pos A.noDividingEdge hn (hq p.1) _ b)
    (γ := fun p => p.2.val) (by fun_prop) fun p => p.2.2
  refine ⟨t, tc, t0, fun p x hx => ?_, fun p hp => h2 p ?_⟩
  · rw [← h1 p, constraintMap, hx]
  · rw [hp, constraintMap]
    congr 1
    funext l
    rw [wmean_one A.noDividingEdge hn (hq p.1), hqx]

/-- The map of Part 5 of the theorem. The two vertices may be equal here. -/
theorem exists_retargeting_box {X Y : Plane →ᵃ[ℝ] ℝ} (hXY : SquareCoordinates P X Y)
    (hN : NoDividingEdge T) (v w : Fin T.n) :
    Nonempty (Retargeting (fun x : ↥(drawingSpace T) => (X (x.val v), Y (x.val w)))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  have hn : 0 < T.n := Fin.pos v
  have hXc : ∀ X : Plane →ᵃ[ℝ] ℝ, Continuous X := fun X => X.continuous_of_finiteDimensional
  -- interior points have coordinates in the open square
  have hopen : ∀ p ∈ interior P.carrier, (X p, Y p) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    intro p hp
    have hB : ∀ x ∈ P.carrier, X x ∈ Icc (0 : ℝ) 1 ∧ Y x ∈ Icc (0 : ℝ) 1 := fun x hx =>
      hXY.mapsTo hx
    have key : ∀ X : Plane →ᵃ[ℝ] ℝ, (∀ x ∈ P.carrier, X x ∈ Icc (0 : ℝ) 1) →
        (∃ c ∈ P.carrier, X c = 0) → (∃ c ∈ P.carrier, X c = 1) → X p ∈ Ioo (0 : ℝ) 1 := by
      rintro X hP ⟨c, -, hc⟩ ⟨c', -, hc'⟩
      have hne : linearPart X ≠ 0 := fun h => by
        have h1 := affine_eq X c
        have h2 := affine_eq X c'
        rw [h, inner_zero_left] at h1 h2
        linarith
      constructor
      · have := aff_pos_of_interior (c := -X 0) hne (A := P.carrier) (fun x hx => by
          have := (hP x hx).1; rw [affine_eq] at this; simp only [aff]; linarith) hp
        rw [affine_eq]; simp only [aff] at this; linarith
      · have := aff_pos_of_interior (w := -linearPart X) (c := X 0 - 1) (neg_ne_zero.2 hne)
          (A := P.carrier) (fun x hx => by
          have := (hP x hx).2; rw [affine_eq] at this
          simp only [aff, inner_neg_left]; linarith) hp
        rw [affine_eq]; simp only [aff, inner_neg_left] at this; linarith
    obtain ⟨c, hc, he⟩ := hXY.surjOn (show ((0 : ℝ), (0 : ℝ)) ∈ _ by simp)
    obtain ⟨c', hc', he'⟩ := hXY.surjOn (show ((1 : ℝ), (1 : ℝ)) ∈ _ by simp)
    exact ⟨key X (fun x hx => (hB x hx).1) ⟨c, hc, congrArg Prod.fst he⟩
        ⟨c', hc', congrArg Prod.fst he'⟩,
      key Y (fun x hx => (hB x hx).2) ⟨c, hc, congrArg Prod.snd he⟩
        ⟨c', hc', congrArg Prod.snd he'⟩⟩
  refine retargeting_of_weights hN hn ?_ ?_ fun q hqc hq hqx => ?_
  · exact ((hXc X).comp ((continuous_apply v).comp continuous_subtype_val)).prodMk
      ((hXc Y).comp ((continuous_apply w).comp continuous_subtype_val))
  · intro x
    exact ⟨(hopen _ (x.2.1 v)).1, (hopen _ (x.2.1 w)).2⟩
  · let u : Fin 2 → Fin T.n := ![v, w]
    obtain ⟨t, tc, t0, h1, h2, h3⟩ := box_retarget
      (Z := ↥(drawingSpace T) × ↥(Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
      (h := fun l p => hit (q p.1) (u l))
      (fun l => continuous_pi fun b => continuous_hit hN hn (hqc.comp continuous_fst)
        (fun p => hq p.1) _ b) (fun l p b => hit_pos hN hn (hq p.1) _ b) hXY
      (a := ![1, 0]) (b := ![0, 1]) (fun l => by fin_cases l <;> simp)
      (fun l => by fin_cases l <;> simp) (by simp) (by simp) (α := fun p => p.2.val.1)
      (β := fun p => p.2.val.2) (by fun_prop) (by fun_prop) (fun p => p.2.2.1) fun p => p.2.2.2
    simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, zero_add] at h1 h2 h3
    refine ⟨t, tc, t0, fun p x hx => ?_, fun p hp => h3 p ?_ ?_⟩
    · rw [hx]
      exact Prod.ext (h1 p) (h2 p)
    · rw [wmean_one hN hn (hq p.1), hqx, hp]
    · rw [wmean_one hN hn (hq p.1), hqx, hp]

end LinearConstraintsConnectedFibresAllDrawings
