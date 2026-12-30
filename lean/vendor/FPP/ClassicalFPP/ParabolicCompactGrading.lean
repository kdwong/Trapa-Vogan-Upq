import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.RationalComoduleExact
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "δ" => Q.ambientPair.adjoint.coact

private theorem compactLevi_ambientCoaction (x : 𝔤) :
    δ x = Q.restriction.toAlgHom.toLinearMap.lTensor 𝔤 (P.adjoint.coact x) := by
  let _ := P.adjoint
  rw [Q.ambient_adjoint, TauCeti.Comodule.corestrict_coact_apply]
  rfl

/-- The compact Levi of the prescribed parabolic fixes its grading element,
as an identity of rational coactions. -/
theorem compactLevi_fixes_grading :
    δ (Q.grading : 𝔤) = (Q.grading : 𝔤) ⊗ₜ[ℂ] (1 : B) := by
  let H := (Q.grading : 𝔤)
  let r := Q.restriction.toAlgHom.toLinearMap
  let z := P.adjoint.coact H - H ⊗ₜ[ℂ] (1 : A)
  have hgen (f : Module.Dual ℂ 𝔤) : r (TensorProduct.lid ℂ A (f.rTensor A z)) = 0 := by
    change TensorProduct.lid ℂ A (f.rTensor A z) ∈ RingHom.ker Q.restriction.toAlgHom.toRingHom
    rw [Q.restriction_kernel]
    change _ ∈ Ideal.span (Set.range fun p : Module.Dual ℂ 𝔤 ↦ TensorProduct.lid ℂ A (p.rTensor A z))
    exact Ideal.subset_span ⟨f, rfl⟩
  have hcoord (f : Module.Dual ℂ 𝔤) (x : 𝔤 ⊗[ℂ] A) :
      TensorProduct.lid ℂ B (f.rTensor B (r.lTensor 𝔤 x)) =
        r (TensorProduct.lid ℂ A (f.rTensor A x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hz : r.lTensor 𝔤 z = 0 := by
    classical
    let b := Module.finBasis ℂ 𝔤
    apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
    rw [map_zero]
    ext i
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply, Finsupp.zero_apply, hcoord]
    exact hgen (b.coord i)
  have hr : r (1 : A) = 1 := Q.restriction.toAlgHom.map_one
  rw [Q.compactLevi_ambientCoaction]
  apply sub_eq_zero.mp
  simpa only [z, map_sub, LinearMap.lTensor_tmul, hr] using hz

theorem compactLevi_bracket (x y : 𝔤) :
    δ ⁅x, y⁆ =
      (TensorProduct.lift (LieAlgebra.ad ℂ 𝔤).toLinearMap).rTensor B
        (TauCeti.Comodule.tensorCombine (δ x ⊗ₜ[ℂ] δ y)) := by
  let _ := P.adjoint
  let _ := TauCeti.Comodule.tensor ℂ A 𝔤 𝔤
  obtain ⟨f, hf⟩ := P.adjoint_bracket
  let d := TensorProduct.lift (LieAlgebra.ad ℂ 𝔤).toLinearMap
  let r := Q.restriction.toAlgHom
  have ep := (f.map_coact_apply (x ⊗ₜ[ℂ] y)).symm
  change P.adjoint.coact (f.toLinearMap (x ⊗ₜ[ℂ] y)) =
    f.toLinearMap.rTensor A ((TauCeti.Comodule.tensor ℂ A 𝔤 𝔤).coact (x ⊗ₜ[ℂ] y)) at ep
  rw [hf, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul] at ep
  change P.adjoint.coact (d (x ⊗ₜ[ℂ] y)) = _ at ep
  have hs : (r.toLinearMap.lTensor 𝔤).comp (d.rTensor A) =
      (d.rTensor B).comp (r.toLinearMap.lTensor (𝔤 ⊗[ℂ] 𝔤)) := by
    apply TensorProduct.ext'
    intro v a
    simp
  have ht := LinearMap.congr_fun
    (TauCeti.Comodule.lTensor_comp_tensorCombine (M := 𝔤) (N := 𝔤) r)
    (P.adjoint.coact x ⊗ₜ[ℂ] P.adjoint.coact y)
  have ht' : r.toLinearMap.lTensor (𝔤 ⊗[ℂ] 𝔤)
      (TauCeti.Comodule.tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] P.adjoint.coact y)) =
        TauCeti.Comodule.tensorCombine (δ x ⊗ₜ[ℂ] δ y) := by
    simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, Q.compactLevi_ambientCoaction] using ht
  change δ (d (x ⊗ₜ[ℂ] y)) = (d.rTensor B) _
  rw [Q.compactLevi_ambientCoaction, ep, ← LinearMap.comp_apply, hs, LinearMap.comp_apply, ht']

/-- The grading operator is a morphism of rational compact Levi modules. -/
theorem compactLevi_gradingAction (x : 𝔤) :
    δ (Q.gradingAction x) = Q.gradingAction.rTensor B (δ x) := by
  change δ ⁅(Q.grading : 𝔤), x⁆ = _
  rw [Q.compactLevi_bracket, Q.compactLevi_fixes_grading]
  generalize δ x = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y b =>
    simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, one_mul, LinearMap.rTensor_tmul]
    rfl
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

/-- Each grading eigenspace is a rational submodule for the compact Levi. -/
def compactLevi_gradingEigenspace (α : ℂ) :
    letI := Q.ambientPair.adjoint
    TauCeti.Subcomodule ℂ B 𝔤 := by
  let _ := Q.ambientPair.adjoint
  let f : TauCeti.Comodule.Hom ℂ B 𝔤 𝔤 :=
    ⟨Q.gradingAction - α • LinearMap.id, by
      apply LinearMap.ext
      intro x
      let D : Module.End ℂ 𝔤 := Q.gradingAction - α • LinearMap.id
      change (D.rTensor B) (δ x) = δ (D x)
      dsimp only [D]
      rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, Q.compactLevi_gradingAction]⟩
  exact RationalComodule.kernel f

theorem compactLevi_gradingEigenspace_toSubmodule (α : ℂ) :
    letI := Q.ambientPair.adjoint
    (Q.compactLevi_gradingEigenspace α).toSubmodule = Q.gradingAction.eigenspace α := by
  let _ := Q.ambientPair.adjoint
  change LinearMap.ker (Q.gradingAction - α • LinearMap.id) = _
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

/-- Every sum of grading eigenspaces has the restricted rational action. -/
def compactLevi_gradingPart (S : Set ℂ) :
    letI := Q.ambientPair.adjoint
    TauCeti.Subcomodule ℂ B 𝔤 :=
  letI := Q.ambientPair.adjoint
  ⨆ z ∈ S, Q.compactLevi_gradingEigenspace z

theorem compactLevi_gradingPart_toSubmodule (S : Set ℂ) :
    letI := Q.ambientPair.adjoint
    (Q.compactLevi_gradingPart S).toSubmodule = Q.gradingPart S := by
  let _ := Q.ambientPair.adjoint
  change (⨆ z ∈ S, Q.compactLevi_gradingEigenspace z).toSubmodule = _
  simp only [TauCeti.Subcomodule.iSup_toSubmodule, Q.compactLevi_gradingEigenspace_toSubmodule]


/-- The opposite parabolic is stable under the rational compact Levi action. -/
def compactLevi_oppositeParabolicSubcomodule :
    letI := Q.ambientPair.adjoint
    TauCeti.Subcomodule ℂ B 𝔤 := by
  let _ := Q.ambientPair.adjoint
  let S := Q.compactLevi_gradingPart {z | z.re = 0} ⊔
    Q.compactLevi_gradingPart {z | z.re < 0}
  have hS : S.toSubmodule = Q.oppositeParabolic.toSubmodule := by
    change (Q.compactLevi_gradingPart {z | z.re = 0} ⊔
      Q.compactLevi_gradingPart {z | z.re < 0}).toSubmodule =
        Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule
    rw [TauCeti.Subcomodule.sup_toSubmodule, Q.compactLevi_gradingPart_toSubmodule,
      Q.compactLevi_gradingPart_toSubmodule, Q.levi_eq_gradingPart, Q.oppositeRadical_eq_gradingPart]
  refine TauCeti.Subcomodule.ofSubmodule Q.oppositeParabolic.toSubmodule ?_
  rw [← hS]
  intro m hm
  exact S.coact_mem hm

/-- The opposite algebraic pair has the restricted adjoint coaction and
the compact Levi Lie algebra inclusion through the common Levi. -/
def oppositePair : GKCoordinates B Q.oppositeParabolic := by
  let _ := Q.ambientPair.adjoint
  have h : Q.l ≤ Q.oppositeParabolic :=
    show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_left
  exact { inclusion := (LieSubalgebra.inclusion h).comp Q.leviPair.inclusion
          adjoint := TauCeti.Subcomodule.instComodule Q.compactLevi_oppositeParabolicSubcomodule }

theorem oppositePair_adjoint :
    (TensorProduct.map Q.oppositeParabolic.incl.toLinearMap LinearMap.id).comp
      Q.oppositePair.adjoint.coact =
        Q.ambientPair.adjoint.coact.comp Q.oppositeParabolic.incl.toLinearMap := by
  let _ := Q.ambientPair.adjoint
  exact (TauCeti.Subcomodule.subtype Q.compactLevi_oppositeParabolicSubcomodule).map_coact

instance oppositePresentation [R : Q.ambientPair.Presentation] : Q.oppositePair.Presentation :=
  R.subalgebra Q.oppositePair Q.levi_inclusion Q.oppositePair_adjoint

end ClassicalFPP.ProperThetaStableParabolic
