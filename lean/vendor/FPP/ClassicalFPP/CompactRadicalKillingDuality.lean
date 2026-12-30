import ClassicalFPP.CompactLeviDeterminant
import ClassicalFPP.CompactParabolicComodules
import ClassicalFPP.CompactOppositeCoinvariantDual
import ClassicalFPP.RationalFiniteDual

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => Q.compactRadicalSubspace
local notation "O" => Q.compactOppositeRadicalSubspace
local notation "cK" => GKCoordinates.adjoint (Q.compactLieAtLeviGroup hC)

/-- The actual compact positive nilradical inside the compact Lie algebra has its restricted rational coaction. -/
abbrev compactPositiveRadicalCoaction : TauCeti.Comodule ℂ B (U) :=
  Q.compactIntersectionComodule hC hB Q.u Q.radicalCoaction Q.radical_adjoint

private theorem negative_atPoint_mem (p : B →ₐ[ℂ] ℂ) {x : P.k} (hx : x ∈ O) :
    atPoint p (cK) x ∈ O := by
  have hi : atPoint p Q.ambientPair.adjoint (x : 𝔤) = (atPoint p (cK) x : 𝔤) :=
    atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) x
  change (atPoint p (cK) x : 𝔤) ∈ Q.oppositeRadical.toSubmodule
  rw [← hi, Q.oppositeRadical_eq_gradingPart]
  exact Q.compactLevi_atPoint_mem_gradingPart p _ (Q.oppositeRadical_eq_gradingPart ▸ hx)

/-- The compact opposite nilradical inside the compact Lie algebra is a rational subcomodule. -/
def compactNegativeRadicalSubcomodule :
    letI := cK
    TauCeti.Subcomodule ℂ B P.k :=
  subcomoduleOfAlgebraicPoints hB (cK) (O) (fun p _ hx ↦ Q.negative_atPoint_mem hC p hx)

/-- The restricted compact Levi coaction on the opposite compact radical subspace. -/
abbrev compactNegativeRadicalCoaction : TauCeti.Comodule ℂ B (O) :=
  letI := cK
  (Q.compactNegativeRadicalSubcomodule hC hB).instComodule

local notation "cU" => Q.compactPositiveRadicalCoaction hC hB
local notation "cO" => Q.compactNegativeRadicalCoaction hC hB

set_option backward.isDefEq.respectTransparency false in
theorem compactPositiveRadicalCoaction_inclusion :
    (U).subtype.rTensor B ∘ₗ (cU).coact = (cK).coact ∘ₗ (U).subtype :=
  Q.compactIntersectionComodule_inclusion hC hB Q.u Q.radicalCoaction Q.radical_adjoint

theorem compactNegativeRadicalCoaction_inclusion :
    (O).subtype.rTensor B ∘ₗ (cO).coact = (cK).coact ∘ₗ (O).subtype :=
  letI := cK
  (TauCeti.Subcomodule.subtype (Q.compactNegativeRadicalSubcomodule hC hB)).map_coact

/-- The actual perfect Killing pairing is preserved by every algebraic compact Levi point. -/
theorem compactRadicalKillingEquiv_atPoint_pair (p : B →ₐ[ℂ] ℂ) (o : O) (v : U) :
    Q.compactRadicalKillingEquiv (atPoint p (cO) o) (atPoint p (cU) v) =
      Q.compactRadicalKillingEquiv o v := by
  have ho : atPoint p Q.ambientPair.adjoint (o : 𝔤) = (atPoint p (cO) o : 𝔤) :=
    (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) o).trans
      (congrArg P.k.incl (atPoint_natural p (O).subtype (Q.compactNegativeRadicalCoaction_inclusion hC hB) o))
  have hv : atPoint p Q.ambientPair.adjoint (v : 𝔤) = (atPoint p (cU) v : 𝔤) :=
    (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) v).trans
      (congrArg P.k.incl (atPoint_natural p (U).subtype (Q.compactPositiveRadicalCoaction_inclusion hC hB) v))
  simpa only [atPointLieEquiv_apply, ho, hv, compactRadicalKillingEquiv_apply] using
    killingForm_of_equiv_apply (atPointLieEquiv p Q.ambientPair.adjoint Q.ambient_preservesBracket)
      (o : 𝔤) (v : 𝔤)

/-- The perfect Killing equivalence intertwines the actual opposite coaction with the positive contragredient coaction. -/
theorem compactRadicalKillingEquiv_colinear :
    Q.compactRadicalKillingEquiv.toLinearMap.rTensor B ∘ₗ (cO).coact =
      (finiteDual (cU) hB).coact ∘ₗ Q.compactRadicalKillingEquiv.toLinearMap := by
  apply colinear_of_algebraicPoints hB
  intro p o
  apply LinearMap.ext
  intro v
  let r : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  change Q.compactRadicalKillingEquiv (atPoint r.ofConv (cO) o) v =
    (atPoint r.ofConv (finiteDual (cU) hB) (Q.compactRadicalKillingEquiv o)) v
  rw [finiteDual_atPoint]
  have he := Q.compactRadicalKillingEquiv_atPoint_pair hC hB r.ofConv o (atPoint (r⁻¹).ofConv (cU) v)
  rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at he
  exact he

/-- The canonical perfect compact radical pairing, bundled as a rational intertwiner. -/
def compactRadicalKillingHom :
    letI := cO
    letI := finiteDual (cU) hB
    Hom ℂ B (O) (Module.Dual ℂ (U)) := by
  letI := cO
  letI := finiteDual (cU) hB
  exact ⟨Q.compactRadicalKillingEquiv.toLinearMap, Q.compactRadicalKillingEquiv_colinear hC hB⟩

/-- The two orders of intersection identify the actual positive compact radical with its subspace in the compact Lie algebra. -/
def compactPositiveRadicalSpaceEquiv : (P.k.comap Q.u.incl) ≃ₗ[ℂ] (U) where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual opposite compact nilradical in its parabolic identifies with its subspace in the compact Lie algebra. -/
def compactOppositeNilradicalSpaceEquiv : Q.compactOppositeNilradical ≃ₗ[ℂ] (O) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val,
    (show Q.oppositeRadical.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_right) x.property⟩,
    x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The perfect Killing pairing for exactly the nilradical and compact positive coefficient used in bottom-layer induction. -/
def compactOppositeNilradicalKillingEquiv :
    Q.compactOppositeNilradical ≃ₗ[ℂ] Module.Dual ℂ (P.k.comap Q.u.incl) :=
  Q.compactOppositeNilradicalSpaceEquiv.trans
    (Q.compactRadicalKillingEquiv.trans Q.compactPositiveRadicalSpaceEquiv.dualMap)

@[simp] theorem compactOppositeNilradicalKillingEquiv_apply
    (x : Q.compactOppositeNilradical) (v : P.k.comap Q.u.incl) :
    Q.compactOppositeNilradicalKillingEquiv x v = killingForm ℂ 𝔤 (x : 𝔤) (v : 𝔤) := rfl

local notation "N" => Q.compactOppositeNilradical
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "cC" => Q.compactRadicalComodule hC hB

set_option backward.isDefEq.respectTransparency false in
/-- The actual compact nilradical Killing pairing is preserved by all rational compact Levi points. -/
theorem compactOppositeNilradicalKilling_atPoint_pair (p : B →ₐ[ℂ] ℂ)
    (x : N) (v : P.k.comap Q.u.incl) :
    Q.compactOppositeNilradicalKillingEquiv (atPoint p (cN) x) (atPoint p (cC) v) =
      Q.compactOppositeNilradicalKillingEquiv x v := by
  let J := Q.oppositeParabolic.comap P.k.incl
  have hx : atPoint p Q.ambientPair.adjoint (x : 𝔤) = (atPoint p (cN) x : 𝔤) :=
    (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) x.val.val).trans
      (congrArg P.k.incl
        ((atPoint_natural p J.incl.toLinearMap (Q.compactOppositeParabolicPair_adjoint hC hB) x.val).trans
          (congrArg J.incl (atPoint_natural p (N).incl.toLinearMap
            (by
              letI := (Q.compactOppositeParabolicPair hC hB).adjoint
              exact (TauCeti.Subcomodule.subtype
                (Q.compactOppositeRadicalSubcomodule hC hB)).map_coact) x))))
  have hv : atPoint p Q.ambientPair.adjoint (v : 𝔤) = (atPoint p (cC) v : 𝔤) :=
    (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC)
      (Q.compactRadicalCompactIncl v)).trans
        (congrArg P.k.incl (atPoint_natural p Q.compactRadicalCompactIncl.toLinearMap
          (Q.compactRadicalComodule_inclusion hC hB) v))
  simpa only [atPointLieEquiv_apply, hx, hv, compactOppositeNilradicalKillingEquiv_apply] using
    killingForm_of_equiv_apply (atPointLieEquiv p Q.ambientPair.adjoint Q.ambient_preservesBracket)
      (x : 𝔤) (v : 𝔤)

/-- The actual opposite compact nilradical is rationally the contragredient of the actual positive compact nilradical. -/
theorem compactOppositeNilradicalKillingEquiv_colinear :
    Q.compactOppositeNilradicalKillingEquiv.toLinearMap.rTensor B ∘ₗ (cN).coact =
      (finiteDual (cC) hB).coact ∘ₗ Q.compactOppositeNilradicalKillingEquiv.toLinearMap := by
  apply colinear_of_algebraicPoints hB
  intro p x
  apply LinearMap.ext
  intro v
  let r : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  change Q.compactOppositeNilradicalKillingEquiv (atPoint r.ofConv (cN) x) v =
    (atPoint r.ofConv (finiteDual (cC) hB) (Q.compactOppositeNilradicalKillingEquiv x)) v
  rw [finiteDual_atPoint]
  have he := Q.compactOppositeNilradicalKilling_atPoint_pair hC hB r.ofConv x (atPoint (r⁻¹).ofConv (cC) v)
  rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive and opposite compact nilradical determinants cancel at every compact Levi point. -/
theorem compactRadical_det_mul_opposite_det_atPoint (p : B →ₐ[ℂ] ℂ) :
    (atPoint p (cC)).det * (atPoint p (cN)).det = 1 := by
  letI := cC
  let a := LinearMap.equivOfIsUnitDet (f := atPoint p (cC)) (by
    rw [det_atPoint p (cC)]
    exact (isUnit_det_coefficientMatrix (C := B) (Module.finBasis ℂ (P.k.comap Q.u.incl))).map p)
  have ha : a.toLinearMap = atPoint p (cC) := LinearMap.ext (fun v ↦ LinearMap.equivOfIsUnitDet_apply _ v)
  have hp (x : N) (v : P.k.comap Q.u.incl) :
      Q.compactOppositeNilradicalKillingEquiv (atPoint p (cN) x) (a v) =
        Q.compactOppositeNilradicalKillingEquiv x v := by
    simpa only [a, LinearMap.equivOfIsUnitDet_apply] using
      Q.compactOppositeNilradicalKilling_atPoint_pair hC hB p x v
  have h := det_mul_det_eq_one_of_perfectPairing
    Q.compactOppositeNilradicalKillingEquiv a (atPoint p (cN)) hp
  rw [ha] at h
  convert h using 1 <;> rfl

end ClassicalFPP.ProperThetaStableParabolic
