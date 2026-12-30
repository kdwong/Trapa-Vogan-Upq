import SharedGK.Modules.Basic
import ClassicalFPP.HeckeTensorOrder
import ClassicalFPP.PairHeckeMultipliers
import SharedGK.HeckeAlgebras.PairRestrictionData
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Equiv.Opposite

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C B ι κ g : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} {Q : GKCoordinates B g} (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "𝓑" => (CompactHecke.algebra S : Type _)
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)
local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "ℋw" => (weakAlgebra S hS hSfin Q hQ : Type _)
local notation "Aop" => (Module.End ℂ ℋ)ᵐᵒᵖ
local notation "ρP" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "ρQ" => EnvelopingCoaction.algebraMap Q.adjoint hQ
local notation "cQ" => coefficientMap S hS hSfin
local notation "θ" => ofTensor S hS hSfin Q hQ
local notation "q₀" => quotient S hS hSfin Q hQ
local notation "pull" => CompactHecke.pullback r.coordinate.toCoalgHom
local notation "RE" => rightEnvelopingQuotient D hD hDfin P hP
local notation "RC" => rightCompactQuotient D hD hDfin P hP

private def envelopingOp : 𝕌 →ₗ[ℂ] Aop :=
  (MulOpposite.opLinearEquiv ℂ).toLinearMap.comp
    (rightEnvelopingQuotientLinear D hD hDfin P hP)

private def compactOp : 𝓑 →ₗ[ℂ] Aop :=
  (MulOpposite.opLinearEquiv ℂ).toLinearMap.comp
    ((rightCompactQuotientLinear D hD hDfin P hP).comp
      ((CompactHecke.pullback r.coordinate.toCoalgHom).toLinearMap.comp (CompactHecke.algebra S).toSubmodule.subtype))

local notation "a" => envelopingOp D hD hDfin hP
local notation "b" => compactOp D hD hDfin S r hP

private theorem envelopingOp_mul (u v : 𝕌) : a (u * v) = a u * a v := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro x
  exact (rightEnvelopingQuotient_mul D hD hDfin P hP u v x).symm

omit [DecidableEq κ] in
private theorem compactOp_mul (f k : 𝓑) : b (f * k) = b f * b k := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro x
  exact (rightCompactQuotient_pullback_mul D hD hDfin P hP r.coordinate.toCoalgHom
    (f : B⋆) (k : B⋆) x).symm

private def applyOp (x : ℋ) : Aop →ₗ[ℂ] ℋ :=
  (LinearMap.applyₗ (R := ℂ) x).comp (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap

private def switchTensor (f : 𝓑) : 𝕌 ⊗[ℂ] B →ₗ[ℂ] Aop :=
  TensorProduct.lift ((LinearMap.mul ℂ Aop).compl₁₂ a (LinearMap.comp b (cQ f)))

local notation "W" => switchTensor D hD hDfin S hS hSfin r hP

private theorem switchTensor_tmul (f : 𝓑) (u : 𝕌) (k : B) :
    W f (u ⊗ₜ[ℂ] k) = a u * b (cQ f k) := rfl

private theorem relativeOrder (f : 𝓑) (u : 𝕌) (x : ℋ) (s : Finset (𝕌 × C))
    (hs : ρP u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    RE u (RC (pull (f : B⋆)) x) =
      ∑ i ∈ s, RC (pull (↑(cQ f (r.coordinate i.2)) : B⋆)) (RE i.1 x) := by
  refine (rightQuotient_change_order D hD hDfin P hP (pull (f : B⋆)) u x s hs).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact congrArg (fun p : WithConv (C →ₗ[ℂ] ℂ) ↦ RC p (RE i.1 x))
    (FullHecke.coefficient_pullback r.coordinate (f : B⋆) i.2)

private theorem evaluateSwitch (f : 𝓑) (u : 𝕌) (x : ℋ) (s : Finset (𝕌 × C))
    (hs : ρP u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    applyOp D hD hDfin hP x (W f (ρQ u)) =
      ∑ i ∈ s, RC (pull (↑(cQ f (r.coordinate i.2)) : B⋆)) (RE i.1 x) := by
  let F := (applyOp D hD hDfin hP x).comp (W f)
  let J := F.comp (r.coordinate.toCoalgHom.toLinearMap.lTensor 𝕌)
  calc
    _ = J (ρP u) := congrArg F (r.enveloping_adjoint hP hQ u)
    _ = J (∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) := congrArg J hs
    _ = ∑ i ∈ s, J (i.1 ⊗ₜ[ℂ] i.2) := map_sum J _ s
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ rfl

omit [DecidableEq κ] in
private theorem unop_compact_mul_enveloping (f : 𝓑) (u : 𝕌) (x : ℋ) :
    MulOpposite.unop (b f * a u) x = RE u (RC (pull (f : B⋆)) x) := rfl

private theorem applyOp_eval (x : ℋ) (z : Aop) :
    applyOp D hD hDfin hP x z = MulOpposite.unop z x := rfl

private theorem opposite_end_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (u v : (Module.End ℂ M)ᵐᵒᵖ)
    (h : ∀ x : M, MulOpposite.unop u x = MulOpposite.unop v x) : u = v :=
  MulOpposite.unop_injective (LinearMap.ext h)

private theorem compactOp_envelopingOp (f : 𝓑) (u : 𝕌) : b f * a u = W f (ρQ u) := by
  let hex := TensorProduct.exists_finset (R := ℂ) (M := 𝕌) (N := C) (ρP u)
  let s := Classical.choose hex
  have hs := Classical.choose_spec hex
  exact opposite_end_ext (M := ℋ) (b f * a u) (W f (ρQ u)) fun x ↦
    (unop_compact_mul_enveloping D hD hDfin S r hP f u x).trans
      ((relativeOrder D hD hDfin S hS hSfin r hP f u x s hs).trans
        ((evaluateSwitch D hD hDfin S hS hSfin r hP hQ f u x s hs).symm.trans
          (applyOp_eval D hD hDfin hP x (W f (ρQ u)))))

local notation "ord" => HeckeOperators.orderedProduct (R := 𝓑) a b

private theorem compactOp_envelopingOp_sum (f : 𝓑) (u : 𝕌) (s : Finset (𝕌 × B))
    (hs : ρQ u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    b f * a u = ∑ i ∈ s, a i.1 * b (cQ f i.2) :=
  (compactOp_envelopingOp D hD hDfin S hS hSfin r hP hQ f u).trans
    ((congrArg (W f) hs).trans ((map_sum (W f) _ s).trans
      (Finset.sum_congr rfl fun i _ ↦ switchTensor_tmul D hD hDfin S hS hSfin r hP f i.1 i.2)))

section Multiplication

attribute [local irreducible] envelopingOp compactOp switchTensor coefficientMap
  EnvelopingCoaction.algebraMap HeckeOperators.orderedProduct

private theorem orderedRight_mul (x y : 𝕌 ⊗[ℂ] 𝓑) :
    ord (HeckeOperators.tensorOperator (R := 𝓑) ρQ cQ x y) = ord x * ord y :=
  HeckeOperators.orderedProduct_mul_apply_of_sum (C := B) (U := 𝕌) (R := 𝓑) (A := Aop) ρQ cQ a b
    (envelopingOp_mul D hD hDfin hP) (compactOp_mul D hD hDfin S r hP)
    (compactOp_envelopingOp_sum D hD hDfin S hS hSfin r hP hQ) x y

end Multiplication

private def weakRightLinear : ℋw →ₗ[ℂ] Aop :=
  LinearMap.comp ord (tensorEquiv S hS hSfin Q hQ).symm.toLinearMap

local notation "L" => weakRightLinear D hD hDfin S hS hSfin r hP hQ

private theorem weakRightLinear_ofTensor (z : 𝕌 ⊗[ℂ] 𝓑) : L (θ z) = ord z :=
  congrArg ord ((tensorEquiv S hS hSfin Q hQ).symm_apply_apply z)

private theorem transfer_product {A B Z : Type*} [Mul A] [Mul Z]
    (p : B → A) (hp : Function.Surjective p) (m : B → B → B)
    (hm : ∀ x y, p (m x y) = p x * p y)
    (F : B → Z) (G : A → Z) (hG : ∀ x, G (p x) = F x)
    (hF : ∀ x y, F (m x y) = F x * F y) (x y : A) : G (x * y) = G x * G y := by
  obtain ⟨x, rfl⟩ := hp x
  obtain ⟨y, rfl⟩ := hp y
  rw [← hm, hG, hF, hG, hG]

private theorem weakRightLinear_mul (x y : ℋw) : L (x * y) = L x * L y :=
  transfer_product (A := ℋw) θ (ofTensor_surjective S hS hSfin Q hQ)
    (fun x y ↦ HeckeOperators.tensorOperator (R := 𝓑) ρQ cQ x y)
    (ofTensor_mul S hS hSfin Q hQ) ord L
    (weakRightLinear_ofTensor D hD hDfin S hS hSfin r hP hQ)
    (orderedRight_mul D hD hDfin S hS hSfin r hP hQ) x y


private def weakRightAction : ℋw →ₙₐ[ℂ] Aop where
  toFun := L
  map_zero' := map_zero L
  map_add' := map_add L
  map_smul' := map_smul L
  map_mul' := weakRightLinear_mul D hD hDfin S hS hSfin r hP hQ

private theorem weakRightAction_tmul (u : 𝕌) (f : 𝓑) :
    weakRightAction D hD hDfin S hS hSfin r hP hQ (θ (u ⊗ₜ[ℂ] f)) = a u * b f :=
  weakRightLinear_ofTensor D hD hDfin S hS hSfin r hP hQ _

omit [DecidableEq κ] in
private theorem differentialOp (Y : AlgebraicGroupLieAlgebra ℂ B) (f : 𝓑) :
    a (UniversalEnvelopingAlgebra.ι ℂ (Q.inclusion Y)) * b f =
      a 1 * b (tangentMultiply S Y f) := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro x
  change RC (pull (f : B⋆)) (RE (UniversalEnvelopingAlgebra.ι ℂ (Q.inclusion Y)) x) =
    RC (pull (toConv (tangentFunctional B Y) * (f : B⋆))) (RE 1 x)
  have hι : Q.inclusion Y = P.inclusion (r.tangent Y) := DFunLike.congr_fun r.inclusion_eq Y
  rw [hι, rightEnvelopingQuotient_one]
  exact rightCompactQuotient_differential_pullback D hD hDfin P hP r.coordinate.toCoalgHom
    (r.tangent Y) Y (r.tangent_eq Y) (f : B⋆) x

private theorem weakRightAction_differential (Y : AlgebraicGroupLieAlgebra ℂ B) (f : 𝓑) :
    weakRightAction D hD hDfin S hS hSfin r hP hQ
      (differentialRelation S hS hSfin Q hQ Y f) = 0 := by
  let G := weakRightAction D hD hDfin S hS hSfin r hP hQ
  let p := θ (UniversalEnvelopingAlgebra.ι ℂ (Q.inclusion Y) ⊗ₜ[ℂ] f)
  let k := θ (1 ⊗ₜ[ℂ] tangentMultiply S Y f)
  have h := weakRightAction_tmul D hD hDfin S hS hSfin r hP hQ
  exact (map_sub G p k).trans (sub_eq_zero.mpr
    ((h _ f).trans ((differentialOp D hD hDfin S r hP Y f).trans (h _ _).symm)))


/-- The right Hecke action associated to restriction of the compact group. -/
def restrictionRightAction : ℋ₀ →ₙₐ[ℂ] Aop :=
  lift S hS hSfin Q hQ (weakRightAction D hD hDfin S hS hSfin r hP hQ)
    (weakRightAction_differential D hD hDfin S hS hSfin r hP hQ)

theorem restrictionRightAction_tmul (u : 𝕌) (f : 𝓑) :
    restrictionRightAction D hD hDfin S hS hSfin r hP hQ (q₀ (θ (u ⊗ₜ[ℂ] f))) = a u * b f := by
  have h := lift_quotient S hS hSfin Q hQ (weakRightAction D hD hDfin S hS hSfin r hP hQ)
    (weakRightAction_differential D hD hDfin S hS hSfin r hP hQ) (θ (u ⊗ₜ[ℂ] f))
  exact h.trans (weakRightAction_tmul D hD hDfin S hS hSfin r hP hQ u f)

set_option maxHeartbeats 600000 in
/-- The smaller Hecke algebra acts on the right in the order indicated by its
right-ordered tensors. -/
theorem restrictionRightAction_rightTensorQuotient (u : 𝕌) (f : 𝓑) (x : ℋ) :
    MulOpposite.unop (restrictionRightAction D hD hDfin S hS hSfin r hP hQ
      (rightTensorQuotient S hS hSfin Q hQ (u ⊗ₜ[ℂ] f))) x =
      RE u (RC (pull (f : B⋆)) x) := by
  let T := HeckeOperators.tensorOrderEquiv (C := B) (V := 𝕌) (E := 𝓑)
    (EnvelopingCoaction.comodule Q.adjoint hQ) cQ
    (coefficientMap_comp S hS hSfin) (coefficientMap_one S hS hSfin)
  let R₀ := restrictionRightAction D hD hDfin S hS hSfin r hP hQ
  have hq (z : 𝕌 ⊗[ℂ] 𝓑) : R₀ (q₀ (θ z)) = ord z :=
    (lift_quotient S hS hSfin Q hQ (weakRightAction D hD hDfin S hS hSfin r hP hQ)
      (weakRightAction_differential D hD hDfin S hS hSfin r hP hQ) _).trans
        (weakRightLinear_ofTensor D hD hDfin S hS hSfin r hP hQ z)
  have hm : (ord).comp (TensorProduct.map (LinearMap.id : 𝕌 →ₗ[ℂ] 𝕌) (cQ f)) = W f := by
    apply TensorProduct.ext'
    intro v k
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      HeckeOperators.orderedProduct_tmul, switchTensor_tmul]
  have h : R₀ (q₀ (θ (T (u ⊗ₜ[ℂ] f)))) = b f * a u := by
    have hT : T (u ⊗ₜ[ℂ] f) = TensorProduct.map LinearMap.id (cQ f) (ρQ u) :=
      @HeckeOperators.tensorOrderEquiv_tmul B 𝕌 𝓑 inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        (EnvelopingCoaction.comodule Q.adjoint hQ) cQ
        (coefficientMap_comp S hS hSfin) (coefficientMap_one S hS hSfin) u f
    calc
      _ = ord (T (u ⊗ₜ[ℂ] f)) := hq _
      _ = ord (TensorProduct.map LinearMap.id (cQ f) (ρQ u)) := congrArg ord hT
      _ = W f (ρQ u) := LinearMap.congr_fun hm (ρQ u)
      _ = b f * a u := (compactOp_envelopingOp D hD hDfin S hS hSfin r hP hQ f u).symm

  exact congrArg (fun A : Aop ↦ MulOpposite.unop A x) h


end ClassicalFPP.PairHecke
