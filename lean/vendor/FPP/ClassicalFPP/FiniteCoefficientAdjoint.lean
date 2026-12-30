import ClassicalFPP.FiniteCoefficientStabilizer
import ClassicalFPP.HopfCotangentInjection
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.PointTangentConjugation
import ClassicalFPP.RationalCompactGKModule

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 5000
set_option Elab.async false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B W : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ B W)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In any rational representation, conjugation of the tangent is
intertwined by the point action. -/
theorem lieAction_conjugateTangent_apply (p : WithConv (B →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ B) (w : W) :
    letI := c
    lieAction W (conjugateTangent p D) (atPoint p.ofConv c w) =
      atPoint p.ofConv c (lieAction W D w) := by
  letI := c
  let ρ := CompactHecke.comoduleAction (C := B) W
  have h := congrArg ρ (tangentFunctional_conjugateTangent p D)
  rw [map_mul, map_mul] at h
  have hh := LinearMap.congr_fun h (atPoint p.ofConv c w)
  change lieAction W (conjugateTangent p D) (atPoint p.ofConv c w) =
    atPoint p.ofConv c (lieAction W D (atPoint (p⁻¹).ofConv c (atPoint p.ofConv c w))) at hh
  rw [← atPoint_convMul c (p⁻¹) p, inv_mul_cancel, atPoint_convOne] at hh
  exact hh

/-- In a tangent-faithful representation, commuting with the
differentiated operator is equivalent to fixing the tangent. -/
theorem commute_atPoint_lieAction_iff (p : WithConv (B →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hi : letI := c; Function.Injective (lieAction (B := B) W)) :
    letI := c
    Commute (atPoint p.ofConv c) (lieAction W D) ↔ conjugateTangent p D = D := by
  letI := c
  constructor
  · intro h
    apply hi
    ext w
    obtain ⟨v, rfl⟩ : ∃ v, atPoint p.ofConv c v = w := ⟨atPoint (p⁻¹).ofConv c w, by
      rw [← atPoint_convMul c p p⁻¹, mul_inv_cancel, atPoint_convOne]⟩
    rw [lieAction_conjugateTangent_apply c p D]
    exact LinearMap.congr_fun h.eq v
  · intro h
    apply LinearMap.ext
    intro w
    simpa only [Module.End.mul_apply, h] using (lieAction_conjugateTangent_apply c p D w).symm

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A₀ g₀ : Type u} {B : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) [CommRing B] [HopfAlgebra ℂ B]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => AlgebraicGroupLieAlgebra ℂ

private theorem finiteAdjoint_differential (i : B →ₐc[ℂ] A) (d : TauCeti.Comodule ℂ B 𝔤)
  (hd : ∀ w, TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (d.coact w) =
    P.adjoint.coact w) (D : L A) :
    letI := d
    lieAction (B := B) 𝔤 (hopfTangentRestriction i D) = ad ℂ 𝔤 (P.inclusion D) := by
  letI := d
  apply LinearMap.ext
  intro w
  change LinearMap.tensorComponent (tangentFunctional B (hopfTangentRestriction i D))
    (d.coact w) = _
  have he : tangentFunctional B (hopfTangentRestriction i D) =
      (tangentFunctional A D).comp i.toAlgHom.toLinearMap :=
    LinearMap.ext (hopfTangentRestriction_apply i D)
  rw [he]
  calc
    _ = LinearMap.tensorComponent (tangentFunctional A D)
        (TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (d.coact w)) := by
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    _ = _ := by rw [hd]; exact P.adjoint_differential D w

/-- Restriction is an isomorphism on tangents once the finite coefficient
group carries the original adjoint representation. -/
def finiteAdjointTangentEquiv (i : B →ₐc[ℂ] A) (d : TauCeti.Comodule ℂ B 𝔤)
    (hd : ∀ w, TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (d.coact w) =
      P.adjoint.coact w) (hi : Function.Injective i)
    (hA : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (hB : ∀ a : B, a * a = a → a = 0 ∨ a = 1) : L A ≃ₗ[ℂ] L B := by
  letI : IsReduced A := isReduced_hopf_overComplex
  letI : IsReduced B := isReduced_hopf_overComplex
  letI : IsDomain A := isDomain_of_connected_reduced_hopf (K := ℂ) hA
  letI : IsDomain B := isDomain_of_connected_reduced_hopf (K := ℂ) hB
  refine LinearEquiv.ofBijective (hopfTangentRestriction i)
    ⟨?_, hopfTangentRestriction_surjective i hi⟩
  intro D E hDE
  apply P.injective_inclusion
  apply LieDerivation.injective_ad_of_center_eq_bot (R := ℂ)
    (LieAlgebra.center_eq_bot (R := ℂ) («L» := 𝔤))
  have h : ad ℂ 𝔤 (P.inclusion D) = ad ℂ 𝔤 (P.inclusion E) := by
    letI := d
    rw [← P.finiteAdjoint_differential i d hd D, ← P.finiteAdjoint_differential i d hd E, hDE]
  apply LieDerivation.ext
  intro x
  change ((LieDerivation.ad ℂ 𝔤 (P.inclusion D) : Module.End ℂ 𝔤) x) =
    ((LieDerivation.ad ℂ 𝔤 (P.inclusion E) : Module.End ℂ 𝔤) x)
  rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieDerivation.coe_ad_apply_eq_ad_apply]
  exact LinearMap.congr_fun h x

variable (i : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₀)) (d : TauCeti.Comodule ℂ B (ℂ ⊗[ℝ] g₀))
  (hd : ∀ w, TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (d.coact w) =
    P.adjoint.coact w) (hi : Function.Injective i)
  (hA : ∀ a : ℂ ⊗[ℝ] A₀, a * a = a → a = 0 ∨ a = 1)
  (hB : ∀ a : B, a * a = a → a = 0 ∨ a = 1)

local notation "e" => P.finiteAdjointTangentEquiv i d hd hi hA hB

include i d hd hi hA hB in
/-- The finite coefficient group has the original faithful differentiated
adjoint action, transported by restriction. -/
theorem finiteAdjoint_differential_of_tangent (D : L B) :
    letI := d
    lieAction (B := B) 𝔤 D = ad ℂ 𝔤 (P.inclusion ((e).symm D)) := by
  have he : hopfTangentRestriction i ((e).symm D) = D := by
    change (e) ((e).symm D) = D
    exact (e).apply_symm_apply D
  simpa only [he] using P.finiteAdjoint_differential i d hd ((e).symm D)

include i d hd hi hA hB in
theorem finiteAdjoint_lieAction_injective :
    letI := d
    Function.Injective (lieAction (B := B) 𝔤) := by
  letI := d
  intro D E h
  apply (e).symm.injective
  apply P.injective_inclusion
  apply LieDerivation.injective_ad_of_center_eq_bot (R := ℂ)
    (LieAlgebra.center_eq_bot (R := ℂ) («L» := 𝔤))
  apply LieDerivation.ext
  intro x
  rw [P.finiteAdjoint_differential_of_tangent i d hd hi hA hB D,
    P.finiteAdjoint_differential_of_tangent i d hd hi hA hB E] at h
  change ((LieDerivation.ad ℂ 𝔤 (P.inclusion ((e).symm D)) : Module.End ℂ 𝔤) x) =
    ((LieDerivation.ad ℂ 𝔤 (P.inclusion ((e).symm E)) : Module.End ℂ 𝔤) x)
  rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieDerivation.coe_ad_apply_eq_ad_apply]
  exact LinearMap.congr_fun h x

include i d hd hi in
theorem finiteAdjoint_preservesBracket :
    EnvelopingCoaction.PreservesBracket (B := B) (g := 𝔤) d := by
  letI := d
  let T := tensor ℂ B 𝔤 𝔤
  let br := TensorProduct.lift (ad ℂ 𝔤).toLinearMap
  have he : corestrictRationalComodule i.toCoalgHom d = P.adjoint :=
    TauCeti.Comodule.ext (LinearMap.ext hd)
  have ht := corestrict_tensor_eq i d d
  change corestrictRationalComodule i.toCoalgHom T = _ at ht
  rw [he] at ht
  letI := P.adjoint
  letI := tensor ℂ A 𝔤 𝔤
  obtain ⟨j, hj⟩ := P.adjoint_bracket
  have hcol : (br.rTensor B).comp T.coact = d.coact.comp br :=
    (corestrict_colinear_iff i.toCoalgHom hi T d br).mp (by
      rw [he, ht]
      simpa only [hj, br, LinearMap.rTensor_def] using j.map_coact)
  intro x y
  have h := LinearMap.congr_fun hcol (x ⊗ₜ[ℂ] y)
  change br.rTensor B (T.coact (x ⊗ₜ[ℂ] y)) = d.coact (br (x ⊗ₜ[ℂ] y)) at h
  rw [show br (x ⊗ₜ[ℂ] y) = ⁅x, y⁆ by
    exact (TensorProduct.lift.tmul (f' := (ad ℂ 𝔤).toLinearMap) x y).trans
      (LieAlgebra.ad_apply ℂ 𝔤 x y)] at h
  simpa only [T, tensor_coact, tensorCoact_tmul] using h.symm

include i d hd hi hA hB in
/-- In any finite coefficient group containing the adjoint coefficients,
the stabilizer of an included tangent vector is the centralizer of the
differentiated operator in a tangent-faithful representation. -/
theorem finiteAdjoint_stabilizes_iff_commute
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B W)
    (hc : letI := c; Function.Injective (lieAction (B := B) W))
    (D : L A) (p : WithConv (B →ₐ[ℂ] ℂ)) :
    letI := c
    atPoint p.ofConv d (P.inclusion D) = P.inclusion D ↔
      Commute (atPoint p.ofConv c) (lieAction (B := B) W (e D)) := by
  letI := c
  have hcoord (t : L A) : coordinateTangentMap i t = e t := by
    have he : e t = hopfTangentRestriction i t := by
      rfl
    rw [he]
    apply tangentFunctional_injective
    exact (coordinateTangentMap_functional i t).trans
      (LinearMap.ext (hopfTangentRestriction_apply i t)).symm
  let k : L B →ₗ⁅ℂ⁆ L A :=
    { toLinearMap := (e).symm.toLinearMap
      map_lie' := fun {x y} ↦ by
        change (e).symm ⁅x, y⁆ = ⁅(e).symm x, (e).symm y⁆
        apply (e).injective
        have hxy : e ⁅(e).symm x, (e).symm y⁆ = ⁅e ((e).symm x), e ((e).symm y)⁆ := by
          simp only [← hcoord, LieHom.map_lie]
        rw [(e).apply_symm_apply, hxy, (e).apply_symm_apply, (e).apply_symm_apply] }
  let K : GKCoordinates B 𝔤 :=
    { inclusion := P.inclusion.comp k
      adjoint := d }
  have hinc (x : L B) : K.inclusion x = P.inclusion ((e).symm x) := rfl
  have hh := K.inclusion_conjugateTangent (P.finiteAdjoint_preservesBracket i d hd hi)
    (fun t x ↦ LinearMap.congr_fun
      (P.finiteAdjoint_differential_of_tangent i d hd hi hA hB t) x)
    (LieAlgebra.center_eq_bot (R := ℂ) («L» := 𝔤)) p (e D)
  rw [hinc, hinc, (e).symm_apply_apply] at hh
  rw [hh, commute_atPoint_lieAction_iff c p (e D) hc]
  constructor
  · intro h
    apply (e).symm.injective
    exact (P.injective_inclusion h).trans ((e).symm_apply_apply D).symm
  · intro h
    rw [h, (e).symm_apply_apply]

end ClassicalFPP.CartanPair
