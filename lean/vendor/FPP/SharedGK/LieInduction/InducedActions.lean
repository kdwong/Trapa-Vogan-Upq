import SharedGK.Modules.Basic
import ClassicalFPP.RationalInduction
import ClassicalFPP.RationalTangent

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups TauCeti.Comodule

open ClassicalFPP.RationalInduction
namespace ClassicalFPP.InducedActions

attribute [local instance 100] LieRing.ofAssociativeRing

universe g v

variable {B : Type*} {𝔤 : Type g} [CommRing B] [Bialgebra ℂ B]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {V : Type v} [AddCommGroup V] [Module ℂ V]
  (k : LieSubalgebra ℂ 𝔤) (σ : k →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "I" => compactLieInducedModule k σ
local notation "N" => compactLieInductionRelations k σ

/-- The ambient Lie algebra action on the balanced induction quotient. -/
abbrev action : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ I :=
  (Algebra.lsmul ℂ ℂ I : U →ₐ[ℂ] Module.End ℂ I).toLieHom.comp ι

variable (P : GKCoordinates B 𝔤) (Q : GKCoordinates B k)
  (c : TauCeti.Comodule ℂ B V) (hc : Q.Equations c σ)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (k.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp k.incl.toLinearMap)

include hc in
/-- The inducing action is a comodule morphism in tensor form. -/
theorem inducing_covariance :
    letI := Q.adjoint; letI := c
    (TensorProduct.lift σ.toLinearMap).rTensor B ∘ₗ (tensor ℂ B k V).coact =
      c.coact.comp (TensorProduct.lift σ.toLinearMap) := by
  let _ := Q.adjoint
  let _ := c
  let _ := tensor ℂ B k V
  obtain ⟨f, h⟩ := hc.2
  have e := f.map_coact
  change f.toLinearMap.rTensor B ∘ₗ (tensor ℂ B k V).coact = c.coact.comp f.toLinearMap at e
  rwa [h] at e

abbrev pairCoaction : TauCeti.Comodule ℂ B (compactLieInducedModule k σ) :=
  coaction k σ P.adjoint hP Q.adjoint c hi (inducing_covariance k σ Q c hc)

theorem pair_covariance :
    letI := P.adjoint
    letI := pairCoaction k σ P Q c hc hP hi
    letI := tensor ℂ B 𝔤 (compactLieInducedModule k σ)
    ∃ f : Hom ℂ B (𝔤 ⊗[ℂ] compactLieInducedModule k σ) (compactLieInducedModule k σ),
      f.toLinearMap = TensorProduct.lift (action k σ).toLinearMap := by
  let W := U ⊗[ℂ] V
  let J := compactLieInducedModule k σ
  let _ := P.adjoint
  let _ := c
  let _ := EnvelopingCoaction.comodule P.adjoint hP
  let _ := tensor ℂ B U V
  let _ := pairCoaction k σ P Q c hc hP hi
  let _ := tensor ℂ B 𝔤 W
  let _ := tensor ℂ B U W
  let _ := tensor ℂ B 𝔤 J
  let q := quotientHom k σ P.adjoint hP Q.adjoint c hi (inducing_covariance k σ Q c hc)
  let T := Hom.tensorMap (EnvelopingCoaction.generatorHom P.adjoint hP) (Hom.id ℂ B W)
  let F := q.comp ((EnvelopingCoaction.freeAction P.adjoint hP c).comp T)
  let G := Hom.tensorMap (Hom.id ℂ B 𝔤) q
  let A := TensorProduct.lift (action k σ).toLinearMap
  have hA : A.comp G.toLinearMap = F.toLinearMap := by
    apply TensorProduct.ext'
    intro x w
    change ι x • q w = q (EnvelopingCoaction.freeAction P.adjoint hP c (ι x ⊗ₜ[ℂ] w))
    rw [EnvelopingCoaction.freeAction_tmul]
    exact ((compactLieInductionRelations k σ).mkQ.map_smul (ι x) w).symm
  refine ⟨⟨A, ?_⟩, rfl⟩
  apply TensorProduct.ext'
  intro x w
  obtain ⟨z, rfl⟩ := (compactLieInductionRelations k σ).mkQ_surjective w
  let t : 𝔤 ⊗[ℂ] W := x ⊗ₜ[ℂ] z
  change A.rTensor B (coact (C := B) (G t)) = coact (C := B) (A (G t))
  rw [← G.map_coact_apply]
  change A.rTensor B (G.toLinearMap.rTensor B (coact (C := B) t)) =
    coact (C := B) (A (G t))
  rw [← LinearMap.rTensor_comp_apply, hA]
  have e := LinearMap.congr_fun hA t
  change A (G t) = F t at e
  rw [e]
  exact F.map_coact_apply t

theorem pair_differential
    (hinc : k.incl.comp Q.inclusion = P.inclusion)
    (hder : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : 𝔤),
        coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    letI := pairCoaction k σ P Q c hc hP hi
    action k σ (P.inclusion D) = coactComponent (tangentFunctional B D) := by
  let J := compactLieInducedModule k σ
  let R := compactLieInductionRelations k σ
  let _ := P.adjoint
  let _ := c
  let _ := EnvelopingCoaction.comodule P.adjoint hP
  let _ := tensor ℂ B U V
  let _ := pairCoaction k σ P Q c hc hP hi
  let q := quotientHom k σ P.adjoint hP Q.adjoint c hi (inducing_covariance k σ Q c hc)
  let j := compactLieInducedGenerator k σ
  let K := ι (P.inclusion D)
  have eK : ι ((Q.inclusion D : k) : 𝔤) = K := by
    exact congrArg ι (DFunLike.congr_fun hinc D)
  have hq (u : U) (v : V) : q (u ⊗ₜ[ℂ] v) = u • j v := by
    change R.mkQ (u ⊗ₜ[ℂ] v) = u • R.mkQ ((1 : U) ⊗ₜ[ℂ] v)
    rw [← R.mkQ.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hbal (u : U) (v : V) :
      q ((u * K) ⊗ₜ[ℂ] v) = q (u ⊗ₜ[ℂ] σ (Q.inclusion D) v) := by
    rw [hq, hq, mul_smul, ← eK, compactLieInducedGenerator_intertwines]
  have hdv (v : V) : coactComponent (tangentFunctional B D) v = σ (Q.inclusion D) v := by
    exact (LinearMap.congr_fun (hc.1 D) v).symm
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := R.mkQ_surjective x
  change K • q w = coactComponent (tangentFunctional B D) (q w)
  rw [RationalComodule.differential_natural D q]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul u v =>
    rw [RationalComodule.differential_tensor,
      EnvelopingCoaction.differential_adjoint P.adjoint hP D (P.inclusion D) (hder D), hdv]
    change K • q (u ⊗ₜ[ℂ] v) =
      q (((K * u - u * K) ⊗ₜ[ℂ] v) + u ⊗ₜ[ℂ] σ (Q.inclusion D) v)
    rw [TensorProduct.sub_tmul, map_add, map_sub, hbal, sub_add_cancel, hq, hq, mul_smul]

end ClassicalFPP.InducedActions
