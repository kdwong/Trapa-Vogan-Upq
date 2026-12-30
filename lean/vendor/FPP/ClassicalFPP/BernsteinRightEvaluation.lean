import ClassicalFPP.HeckeDifferentialIdeal
import ClassicalFPP.HeckeTensorOrder

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g V M : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "T" => U ⊗[ℂ] ℛ
local notation "W" => (weakAlgebra D hD hfin P hP : Type _)
local notation "O" => rightTensorEquiv D hD hfin P hP
local notation "ℋ" => algebra D hD hfin P hP
local notation "I" => differentialIdeal D hD hfin P hP

variable (ρ : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ V)
  (evalCompact : (CompactHecke.algebra D : Type _) ⊗[ℂ] V →ₗ[ℂ] M)

set_option maxHeartbeats 650000 in
/-- A compact tensor map evaluates a right-ordered weak tensor by applying its
enveloping factor to the coefficient. -/
def weakRightEvaluation : W →ₗ[ℂ] V →ₗ[ℂ] M := by
  let L : ℛ →ₗ[ℂ] V →ₗ[ℂ] M := TensorProduct.curry
    (R := ℂ) (R₂ := ℂ) (M := ℛ) (N := V) (P₂ := M) (σ₁₂ := RingHom.id ℂ) evalCompact
  let B : ℛ →ₗ[ℂ] U →ₗ[ℂ] V →ₗ[ℂ] M :=
    (LinearMap.llcomp ℂ V V M).compl₁₂ L ρ.toLinearMap
  let G : T →ₗ[ℂ] V →ₗ[ℂ] M := TensorProduct.lift
    (R := ℂ) (R₂ := ℂ) (M := U) (N := ℛ) (P₂ := V →ₗ[ℂ] M) (σ₁₂ := RingHom.id ℂ) B.flip
  exact G.comp (O).symm.toLinearMap



local notation "F" => weakRightEvaluation D hD hfin P hP ρ evalCompact

@[simp] theorem weakRightEvaluation_rightTensorEquiv_tmul (u : U) (f : ℛ) (x : V) :
    F (O (u ⊗ₜ[ℂ] f)) x = evalCompact (f ⊗ₜ[ℂ] ρ u x) := by
  unfold weakRightEvaluation
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
    LinearMap.llcomp_apply, TensorProduct.curry_apply, AlgHom.toLinearMap_apply]


set_option maxHeartbeats 500000 in
theorem weakRightEvaluation_rightEnveloping (u : U) (a : W) (x : V) :
    F (rightEnveloping D hD hfin P hP u a) x = F a (ρ u x) := by
  obtain ⟨z, rfl⟩ := (O).surjective a
  rw [rightEnveloping_rightTensorEquiv D hD hfin P hP u z]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul v f =>
    change F (O ((v * u) ⊗ₜ[ℂ] f)) x = F (O (v ⊗ₜ[ℂ] f)) (ρ u x)
    rw [weakRightEvaluation_rightTensorEquiv_tmul D hD hfin P hP ρ evalCompact (v * u) f x,
      weakRightEvaluation_rightTensorEquiv_tmul D hD hfin P hP ρ evalCompact v f (ρ u x),
      map_mul, Module.End.mul_apply]

variable (hC : AlgebraicPointsSeparate C)
  (hder : letI := P.adjoint
    ∀ (Y : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C Y) x = ⁅P.inclusion Y, x⁆)
  (hconj : ∀ (p : WithConv (C →ₐ[ℂ] ℂ)) (Y : AlgebraicGroupLieAlgebra ℂ C),
    atPoint p.ofConv P.adjoint (P.inclusion Y) = P.inclusion (conjugateTangent p Y))

/-- A right-ordered evaluation descends once it vanishes on the original compact
differential relations. -/
def rightEvaluation
    (h : ∀ Y f, F (differentialRelation D hD hfin P hP Y f) = 0) :
    ℋ →ₗ[ℂ] V →ₗ[ℂ] M :=
  LinearIdealQuotient.liftLinear I (ideal_smul_mem D hD hfin P hP I) F fun a ha ↦ by
    have hs : differentialEnvelopingMultiples D hD hfin P hP ≤ LinearMap.ker F := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨⟨Y, f⟩, u⟩, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      rw [weakRightEvaluation_rightEnveloping D hD hfin P hP ρ evalCompact]
      simp only [h Y f, LinearMap.zero_apply]
    exact (LinearMap.mem_ker.mp (hs
      ((differentialIdeal_mem_iff_mem_envelopingMultiples D hD hfin P hP hC hder hconj a).mp ha)))

@[simp] theorem rightEvaluation_quotient
    (h : ∀ Y f, F (differentialRelation D hD hfin P hP Y f) = 0) (a : W) :
    rightEvaluation D hD hfin P hP ρ evalCompact hC hder hconj h
        (quotient D hD hfin P hP a) = F a := rfl

theorem rightEvaluation_rightEnveloping
    (h : ∀ Y f, F (differentialRelation D hD hfin P hP Y f) = 0)
    (u : U) (a : ℋ) (x : V) :
    rightEvaluation D hD hfin P hP ρ evalCompact hC hder hconj h
        (rightEnvelopingQuotient D hD hfin P hP u a) x =
      rightEvaluation D hD hfin P hP ρ evalCompact hC hder hconj h a (ρ u x) := by
  obtain ⟨b, rfl⟩ := quotient_surjective D hD hfin P hP a
  exact weakRightEvaluation_rightEnveloping D hD hfin P hP ρ evalCompact u b x

end ClassicalFPP.PairHecke
