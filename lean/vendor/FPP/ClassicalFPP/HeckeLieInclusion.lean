import SharedGK.Modules.Basic
import ClassicalFPP.HeckeTensorOrder
import ClassicalFPP.PairHeckeMultipliers

noncomputable section

open WithConv

set_option maxHeartbeats 1000000
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g h : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} {Q : GKCoordinates C h}
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (j : h →ₗ⁅ℂ⁆ g)
  (hco : (j.toLinearMap.rTensor C).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)
  (hinc : j.comp Q.inclusion = P.inclusion)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "V" => UniversalEnvelopingAlgebra ℂ h
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "F" => TauCeti.UniversalEnvelopingAlgebra.map ℂ j
local notation "J" => (LinearMap.rTensor ℛ (AlgHom.toLinearMap F))
local notation "δP" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "δQ" => EnvelopingCoaction.algebraMap Q.adjoint hQ
local notation "c" => coefficientMap D hD hfin
local notation "mP" => HeckeOperators.tensorOperator (C := C) (R := ℛ) δP c
local notation "mQ" => HeckeOperators.tensorOperator (C := C) (R := ℛ) δQ c
local notation "ϕ" => ofTensor D hD hfin P hP
local notation "ψ" => ofTensor D hD hfin Q hQ
local notation "WQ" => (weakAlgebra D hD hfin Q hQ : Type _)
local notation "WP" => (weakAlgebra D hD hfin P hP : Type _)

include hco in
private theorem map_ordered_mul (a b : V ⊗[ℂ] ℛ) : J (mQ a b) = mP (J a) (J b) := by
  have hpure (u v : V) (f k : ℛ) :
      J (mQ (u ⊗ₜ[ℂ] f) (v ⊗ₜ[ℂ] k)) =
        mP (F u ⊗ₜ[ℂ] f) (F v ⊗ₜ[ℂ] k) := by
    have hn : δP (F v) = (LinearMap.rTensor C (AlgHom.toLinearMap F)) (δQ v) :=
      (LinearMap.congr_fun (EnvelopingCoaction.natural Q.adjoint hQ P.adjoint hP j hco) v).symm
    rw [HeckeOperators.tensorOperator_tmul, HeckeOperators.tensorOperator_tmul,
      Module.End.mul_apply, Module.End.mul_apply,
      HeckeOperators.leftConvolution_tmul, HeckeOperators.leftConvolution_tmul, hn]
    generalize δQ v = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul w a =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.id_apply,
        HeckeOperators.leftEnveloping_tmul, AlgHom.toLinearMap_apply, map_mul]
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | tmul u f =>
    induction b using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul v k => exact hpure u v f k

/-- At fixed compact group, an equivariant map of Lie algebras induces a homomorphism
on the weak Hecke algebras. -/
def weakLieInclusion : WQ →ₙₐ[ℂ] WP := by
  let e := tensorEquiv D hD hfin Q hQ
  let L := (ϕ).comp ((J).comp e.symm.toLinearMap)
  refine
    { toFun := L
      map_zero' := map_zero L
      map_add' := map_add L
      map_smul' := map_smul L
      map_mul' := ?_ }
  intro x y
  obtain ⟨a, rfl⟩ := ofTensor_surjective D hD hfin Q hQ x
  obtain ⟨b, rfl⟩ := ofTensor_surjective D hD hfin Q hQ y
  rw [← ofTensor_mul D hD hfin Q hQ a b]
  change ϕ (J (e.symm (e (mQ a b)))) = ϕ (J (e.symm (e a))) * ϕ (J (e.symm (e b)))
  simp only [LinearEquiv.symm_apply_apply]
  rw [map_ordered_mul D hD hfin hP hQ j hco, ofTensor_mul D hD hfin P hP (J a) (J b)]


local notation "W" => weakLieInclusion D hD hfin hP hQ j hco

@[simp] theorem weakLieInclusion_ofTensor (z : V ⊗[ℂ] ℛ) : W (ψ z) = ϕ (J z) :=
  congrArg (fun z' ↦ ϕ (J z')) ((tensorEquiv D hD hfin Q hQ).symm_apply_apply z)

theorem weakLieInclusion_rightEnveloping (u : V) (a : WQ) :
    W (rightEnveloping D hD hfin Q hQ u a) =
      rightEnveloping D hD hfin P hP (F u) (W a) := by
  obtain ⟨s, hs⟩ := rightEnveloping_eq_mul D hD hfin Q hQ u a
  obtain ⟨t, ht⟩ := rightEnveloping_eq_mul D hD hfin P hP (F u) (W a)
  rw [hs (s ∪ t) Finset.subset_union_left, ht (s ∪ t) Finset.subset_union_right,
    map_mul, weakLieInclusion_ofTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]

/-- Equivariant Lie inclusion preserves the right ordering of pure Hecke tensors. -/
theorem weakLieInclusion_rightTensorEquiv_tmul (u : V) (f : ℛ) :
    W (rightTensorEquiv D hD hfin Q hQ (u ⊗ₜ[ℂ] f)) =
      rightTensorEquiv D hD hfin P hP (F u ⊗ₜ[ℂ] f) := by
  rw [rightTensorEquiv_tmul D hD hfin Q hQ u f, rightTensorEquiv_tmul D hD hfin P hP (F u) f,
    weakLieInclusion_rightEnveloping D hD hfin hP hQ j hco u (ψ (1 ⊗ₜ[ℂ] f))]
  apply congrArg (rightEnveloping D hD hfin P hP (F u))
  exact (weakLieInclusion_ofTensor D hD hfin hP hQ j hco (1 ⊗ₜ[ℂ] f)).trans
    (congrArg ϕ (congrArg (fun v : U ↦ v ⊗ₜ[ℂ] f) (F).map_one))


theorem weakLieInclusion_rightCompact (f : WithConv (C →ₗ[ℂ] ℂ)) (a : WQ) :
    W (rightCompact D hD hfin Q hQ f a) =
      rightCompact D hD hfin P hP f (W a) := by
  obtain ⟨s, hs⟩ := rightCompact_eq_mul D hD hfin Q hQ f a
  obtain ⟨t, ht⟩ := rightCompact_eq_mul D hD hfin P hP f (W a)
  let k := CompactHecke.rightMul D f (CompactHecke.localUnit D hD (s ∪ t))
  have hk : W (ψ ((1 : V) ⊗ₜ[ℂ] k)) = ϕ ((1 : U) ⊗ₜ[ℂ] k) :=
    (weakLieInclusion_ofTensor D hD hfin hP hQ j hco (1 ⊗ₜ[ℂ] k)).trans
      (congrArg ϕ (congrArg (fun u : U ↦ u ⊗ₜ[ℂ] k) (F).map_one))
  calc
    _ = W (a * ψ ((1 : V) ⊗ₜ[ℂ] k)) := congrArg W (hs (s ∪ t) Finset.subset_union_left)
    _ = W a * ϕ ((1 : U) ⊗ₜ[ℂ] k) :=
      ((W).map_mul _ _).trans (congrArg (W a * ·) hk)
    _ = _ := (ht (s ∪ t) Finset.subset_union_right).symm


include hinc in
theorem weakLieInclusion_differentialRelation (Y : AlgebraicGroupLieAlgebra ℂ C) (f : ℛ) :
    W (differentialRelation D hD hfin Q hQ Y f) =
      differentialRelation D hD hfin P hP Y f := by
  simp only [differentialRelation, map_sub, weakLieInclusion_ofTensor, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι, map_one]
  rw [show j (Q.inclusion Y) = P.inclusion Y from DFunLike.congr_fun hinc Y]

/-- The map induced by an equivariant Lie homomorphism compatible with the compact
tangent inclusion descends to the Hecke algebras of the pairs. -/
def lieInclusion : algebra D hD hfin Q hQ →ₙₐ[ℂ] algebra D hD hfin P hP :=
  lift D hD hfin Q hQ ((quotient D hD hfin P hP).comp W) fun Y f ↦ by
    change quotient D hD hfin P hP (W (differentialRelation D hD hfin Q hQ Y f)) = 0
    rw [weakLieInclusion_differentialRelation D hD hfin hP hQ j hco hinc,
      differentialRelation, map_sub, quotient_differential, sub_self]

@[simp] theorem lieInclusion_quotient (a : WQ) :
    lieInclusion D hD hfin hP hQ j hco hinc (quotient D hD hfin Q hQ a) =
      quotient D hD hfin P hP (W a) := rfl

local notation "L" => lieInclusion D hD hfin hP hQ j hco hinc

theorem lieInclusion_tensorQuotient_tmul (u : V) (f : ℛ) :
    L (tensorQuotient D hD hfin Q hQ (u ⊗ₜ[ℂ] f)) =
      tensorQuotient D hD hfin P hP (F u ⊗ₜ[ℂ] f) := by
  change quotient D hD hfin P hP (W (ψ (u ⊗ₜ[ℂ] f))) =
    quotient D hD hfin P hP (ϕ (F u ⊗ₜ[ℂ] f))
  exact congrArg (quotient D hD hfin P hP)
    (weakLieInclusion_ofTensor D hD hfin hP hQ j hco (u ⊗ₜ[ℂ] f))

theorem lieInclusion_compactTensorQuotient (f : ℛ) :
    L (compactTensorQuotient D hD hfin Q hQ f) =
      compactTensorQuotient D hD hfin P hP f :=
  (lieInclusion_tensorQuotient_tmul D hD hfin hP hQ j hco hinc 1 f).trans
    (congrArg (fun u : U ↦ tensorQuotient D hD hfin P hP (u ⊗ₜ[ℂ] f)) (F).map_one)

theorem lieInclusion_rightEnvelopingQuotient (u : V) (a : algebra D hD hfin Q hQ) :
    L (rightEnvelopingQuotient D hD hfin Q hQ u a) =
      rightEnvelopingQuotient D hD hfin P hP (F u) (L a) := by
  obtain ⟨b, rfl⟩ := quotient_surjective D hD hfin Q hQ a
  exact congrArg (quotient D hD hfin P hP)
    (weakLieInclusion_rightEnveloping D hD hfin hP hQ j hco u b)

theorem lieInclusion_rightCompactQuotient (f : WithConv (C →ₗ[ℂ] ℂ))
    (a : algebra D hD hfin Q hQ) :
    L (rightCompactQuotient D hD hfin Q hQ f a) =
      rightCompactQuotient D hD hfin P hP f (L a) := by
  obtain ⟨b, rfl⟩ := quotient_surjective D hD hfin Q hQ a
  exact congrArg (quotient D hD hfin P hP)
    (weakLieInclusion_rightCompact D hD hfin hP hQ j hco f b)


end ClassicalFPP.PairHecke
