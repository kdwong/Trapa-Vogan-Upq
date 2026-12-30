import ClassicalFPP.OppositeInducedGrading
import ClassicalFPP.OppositeInducedInfinitesimalCharacter
import ClassicalFPP.ParabolicRadicalOrbit
import ClassicalFPP.ParabolicDeformationDirection
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped BigOperators TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem exists_eigenvector_of_diagonal
    {X Y I : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (D : Module.End ℂ X) (E : X ≃ₗ[ℂ] (I →₀ Y)) (w : I → ℂ)
    (hD : ∀ x i, E (D x) i = w i • E x i)
    (W : Submodule ℂ X) (hW : W ≠ ⊥) (hstable : ∀ x ∈ W, D x ∈ W) :
    ∃ (z : ℂ) (x : X), x ∈ W ∧ x ≠ 0 ∧ D x = z • x := by
  classical
  let P (n : ℕ) := ∃ x ∈ W, x ≠ 0 ∧ (E x).support.card = n
  have hP : ∃ n, P n := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp hW
    exact ⟨_, x, hx, hx0, rfl⟩
  obtain ⟨x, hx, hx0, hc⟩ := Nat.find_spec hP
  have hnonempty : (E x).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h ↦ hx0 (E.injective (h.trans E.map_zero.symm)))
  obtain ⟨i, hi⟩ := hnonempty
  refine ⟨w i, x, hx, hx0, sub_eq_zero.mp ?_⟩
  let y := D x - w i • x
  change y = 0
  by_contra hy
  have hcoord (j : I) : E y j = (w j - w i) • E x j := by
    simp only [y, map_sub, Finsupp.sub_apply, hD, map_smul, Finsupp.smul_apply, sub_smul]
  have hsub : (E y).support ⊆ (E x).support.erase i := by
    intro j hj
    have hn := Finsupp.mem_support_iff.mp hj
    rw [hcoord] at hn
    refine Finset.mem_erase.mpr ⟨?_, Finsupp.mem_support_iff.mpr ?_⟩
    · intro e
      subst j
      simp at hn
    · intro e
      simp [e] at hn
  have hle := Nat.find_min' hP
    (show P (E y).support.card from ⟨y, W.sub_mem (hstable x hx) (W.smul_mem _ hx), hy, rfl⟩)
  exact (not_le_of_gt ((Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hi))) (hc.trans_le hle)

private theorem exists_negative_grading_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, Q.gradingAction.HasEigenvalue z → z.re < 0 → δ ≤ -z.re := by
  classical
  let F : Set ℂ := {z | Q.gradingAction.HasEigenvalue z ∧ z.re < 0}
  have hF : F.Finite := Q.gradingAction.finite_hasEigenvalue.subset (fun _ hz ↦ hz.1)
  let S := insert (1 : ℝ) (hF.toFinset.image fun z ↦ -z.re)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · have h := Finset.mem_insert.mp (S.min'_mem hS)
    rcases h with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨z, hz, rfl'⟩ := Finset.mem_image.mp h
      exact rfl' ▸ neg_pos.mpr (hF.mem_toFinset.mp hz).2
  · intro z hz hneg
    exact S.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨z, hF.mem_toFinset.mpr ⟨hz, hneg⟩, rfl⟩))

/-- The grading element belongs to the center of the Levi enveloping algebra. -/
theorem gradingInLevi_mem_center :
    (ι Q.gradingInLevi : U Q.l) ∈ Subalgebra.center ℂ (U Q.l) := by
  rw [Subalgebra.mem_center_iff]
  intro u
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    have hb : ⁅x, Q.gradingInLevi⁆ = 0 := by
      apply Subtype.ext
      change ⁅(x : 𝔤), (Q.grading : 𝔤)⁆ = (0 : 𝔤)
      rw [← lie_skew, Q.grading_centralizes_levi x, neg_zero]
    change (ι x : U Q.l) * ι Q.gradingInLevi = ι Q.gradingInLevi * ι x
    apply sub_eq_zero.mp
    rw [← LieRing.of_associative_ring_bracket, ← (ι : Q.l →ₗ⁅ℂ⁆ U Q.l).map_lie, hb, map_zero]
  | algebraMap c => exact Algebra.commutes c _
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- On a Levi module with infinitesimal character the grading element acts by a scalar. -/
theorem exists_gradingInLevi_scalar_of_infinitesimalCharacter
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter σ χ) :
    ∃ s : ℂ, ∀ v, σ Q.gradingInLevi v = s • v := by
  let z : Subalgebra.center ℂ (U Q.l) := ⟨ι Q.gradingInLevi, Q.gradingInLevi_mem_center⟩
  refine ⟨χ z, fun v ↦ ?_⟩
  have e := hχ z v
  change UniversalEnvelopingAlgebra.lift ℂ σ (ι Q.gradingInLevi) v = χ z • v at e
  rwa [UniversalEnvelopingAlgebra.lift_ι_apply] at e

section

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (s : ℂ)

local notation "M" => compactLieInducedModule Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection)
local notation "T" => ι (Q.grading : 𝔤)

/-- A nonzero submodule of opposite enveloping induction contains a nonzero
grading eigenvector annihilated by the opposite nilradical. -/
theorem exists_oppositeInduced_primitive
    (hs : ∀ v, σ Q.gradingInLevi v = s • v)
    (W : Submodule (U 𝔤) M) (hW : W ≠ ⊥) :
    ∃ (z : ℂ) (m : M), m ∈ W ∧ m ≠ 0 ∧ T • m = z • m ∧
      ∀ x : Q.oppositeRadical, ι (x : 𝔤) • m = 0 := by
  classical
  obtain ⟨I, deg, E, hzero, hpos, _, hdiag⟩ := Q.exists_oppositeInducedGrading σ s hs
  have hlower {z : ℂ} {m : M} (hm : m ≠ 0) (he : T • m = z • m) : s.re ≤ z.re := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
      (fun h ↦ hm (E.injective (h.trans E.map_zero.symm)))
    have e := congrArg (fun n ↦ E n i) he
    rw [hdiag, map_smul, Finsupp.smul_apply] at e
    have hw : s + deg i = z :=
      (smul_left_injective ℂ (Finsupp.mem_support_iff.mp hi)) e
    rw [← hw, Complex.add_re]
    by_cases h : i = 0
    · rw [h, hzero, Complex.zero_re, add_zero]
    · exact le_add_of_nonneg_right (hpos i h).le
  let D : Module.End ℂ M := Algebra.lsmul ℂ ℂ M T
  let W₀ := W.restrictScalars ℂ
  have hW₀ : W₀ ≠ ⊥ := by
    obtain ⟨m, hm, hm₀⟩ := (Submodule.ne_bot_iff W).mp hW
    exact (Submodule.ne_bot_iff W₀).mpr ⟨m, hm, hm₀⟩
  obtain ⟨z, m, hm, hm₀, hzm⟩ := exists_eigenvector_of_diagonal D E (fun i ↦ s + deg i)
    hdiag W₀ hW₀ (fun x hx ↦ W.smul_mem T hx)
  obtain ⟨δ, hδ, hbound⟩ := Q.exists_negative_grading_bound
  have hmove {m : M} (h : ∃ x : Q.oppositeRadical, ι (x : 𝔤) • m ≠ 0) :
      ∃ (r : ℂ) (x : 𝔤), r.re < 0 ∧ x ∈ Q.gradingAction.eigenspace r ∧ ι x • m ≠ 0 := by
    obtain ⟨x, hx⟩ := h
    have hmem : (x : 𝔤) ∈ Q.gradingPart {r | r.re < 0} :=
      Q.oppositeRadical_eq_gradingPart ▸ x.property
    by_contra! hn
    have hall (y : 𝔤) (hy : y ∈ Q.gradingPart {r | r.re < 0}) : ι y • m = 0 := by
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, add_smul, hx, hy, add_zero]
      | mem r y hy =>
        by_cases hr : r ∈ {r : ℂ | r.re < 0}
        · exact hn r y hr (by simpa only [iSup_pos hr] using hy)
        · have hy₀ : y = 0 := by simpa only [iSup_neg hr, Submodule.mem_bot] using hy
          simp [hy₀]
    exact hx (hall x hmem)
  have hsearch (n : ℕ) : ∀ (z : ℂ) (m : M), m ∈ W → m ≠ 0 → T • m = z • m →
      z.re - s.re < (n : ℝ) * δ →
      ∃ (w : ℂ) (y : M), y ∈ W ∧ y ≠ 0 ∧ T • y = w • y ∧
        ∀ x : Q.oppositeRadical, ι (x : 𝔤) • y = 0 := by
    induction n with
    | zero =>
      intro z m hm hm₀ he hb
      have hl := hlower hm₀ he
      simp only [Nat.cast_zero, zero_mul] at hb
      linarith
    | succ n ih =>
      intro z m hm hm₀ he hb
      by_cases hk : ∀ x : Q.oppositeRadical, ι (x : 𝔤) • m = 0
      · exact ⟨z, m, hm, hm₀, he, hk⟩
      · obtain ⟨r, x, hr, hx, hxm⟩ := hmove (not_forall.mp hk)
        have hx₀ : x ≠ 0 := by
          intro hx₀
          simp [hx₀] at hxm
        have hμ : Q.gradingAction.HasEigenvalue r :=
          Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx₀⟩
        have hbr : ⁅(Q.grading : 𝔤), x⁆ = r • x := Module.End.mem_eigenspace_iff.mp hx
        have hshift : T • (ι x • m) = (z + r) • (ι x • m) := by
          simpa only [pbwMonomial_cons, pbwMonomial_nil, mul_one, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero] using
            enveloping_word_smul_eigenvalue _ (fun _ : Unit ↦ x) m z (fun _ ↦ r) he (fun _ ↦ hbr) [()]
        apply ih (z + r) (ι x • m) (W.smul_mem _ hm) hxm hshift
        have hstep := hbound r hμ hr
        rw [Complex.add_re]
        rw [Nat.cast_succ, add_mul, one_mul] at hb
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((z.re - s.re) / δ)
  exact hsearch n z m hm hm₀ hzm ((div_lt_iff₀ hδ).mp hn)

end

/-- An opposite-nilradical invariant vector on the weakly good deformation
ray cannot have a Levi central character whose ambient parameter differs
from the inducing parameter by a nonzero sum of nilradical roots. -/
theorem oppositePrimitive_radicalRootSum_absurd
    {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (U 𝔤) V]
    [IsScalarTower ℂ (U 𝔤) V]
    (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (t : ℝ) (ht : 0 ≤ t)
    (n : Q.C.h.root → ℕ)
    (hn : ∀ β : Q.C.h.root, n β ≠ 0 → 0 < (Q.C.rootSystem.root β Q.grading).re)
    (hne : ∃ β, n β ≠ 0)
    (m : V) (hm₀ : m ≠ 0) (hm : ∀ x : Q.oppositeRadical, ι (x : 𝔤) • m = 0)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ)
    (hLevi : ∀ a : Subalgebra.center ℂ (U Q.l),
      TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.l.incl a.val • m = χ a • m) :
    let ν := (lam + (t : ℂ) • Q.rhoU) + Q.rhoU
    (∀ z : Subalgebra.center ℂ (U 𝔤), z.val • m = Q.C.centralCharacter ν z • m) →
    χ.comp (ParabolicPBW.centralProjection Q) =
        Q.C.centralCharacter (ν + ∑ β : Q.C.h.root, (n β : ℂ) • Q.C.rootSystem.root β) →
    False := by
  dsimp only
  intro hambient hshift
  exact Q.centralCharacter_add_radicalRootSum_ne lam hgood t ht n hn hne
    (hshift.symm.trans (Q.oppositePrimitive_projectedCharacter_eq m hm₀ hm χ _ hLevi hambient))

end ClassicalFPP.ProperThetaStableParabolic
