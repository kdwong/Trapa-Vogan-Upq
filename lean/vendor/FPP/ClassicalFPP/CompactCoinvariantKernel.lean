import ClassicalFPP.CompactCoinvariantExactness
import ClassicalFPP.RationalComoduleExact

noncomputable section

open TauCeti.Comodule

namespace ClassicalFPP.CompactHecke

variable {B V W ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  (D : ι → TauCeti.Subcoalgebra ℂ B) (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

include D hD i₀ h₀ in
/-- Normalized averaging makes rational compact coinvariants preserve injections. -/
theorem coinvariantMap_injective (F : Hom ℂ B V W) (hF : Function.Injective F.toLinearMap) :
    Function.Injective (coinvariantMap F) := by
  intro x y h
  apply (coinvariantsEquivInvariants (V := V) D hD i₀ h₀).injective
  apply Subtype.ext
  apply hF
  exact (coinvariantsEquivInvariants_natural D hD i₀ h₀ F x).symm.trans
    ((congrArg (fun z : RationalCoinvariants (C := B) (V := W) ↦
      (coinvariantsEquivInvariants D hD i₀ h₀ z : W)) h).trans
        (coinvariantsEquivInvariants_natural D hD i₀ h₀ F y))

/-- Inclusion of a rational kernel into its coefficient space. -/
def rationalKernelInclusion (F : Hom ℂ B V W) :
    letI : TauCeti.Comodule ℂ B (LinearMap.ker F.toLinearMap) := (RationalComodule.kernel F).instComodule
    Hom ℂ B (LinearMap.ker F.toLinearMap) V := by
  letI : TauCeti.Comodule ℂ B (LinearMap.ker F.toLinearMap) := (RationalComodule.kernel F).instComodule
  exact ⟨(LinearMap.ker F.toLinearMap).subtype,
    (TauCeti.Subcomodule.subtype (RationalComodule.kernel F)).map_coact⟩

include D hD i₀ h₀ in
/-- Rational compact coinvariants commute with linear kernels. -/
def coinvariantKernelEquiv (F : Hom ℂ B V W) :
    letI : TauCeti.Comodule ℂ B (LinearMap.ker F.toLinearMap) := (RationalComodule.kernel F).instComodule
    RationalCoinvariants (C := B) (V := LinearMap.ker F.toLinearMap) ≃ₗ[ℂ] LinearMap.ker (coinvariantMap F) := by
  letI : TauCeti.Comodule ℂ B (LinearMap.ker F.toLinearMap) := (RationalComodule.kernel F).instComodule
  let i := rationalKernelInclusion F
  have hinj : Function.Injective i.toLinearMap := by
    change Function.Injective (LinearMap.ker F.toLinearMap).subtype
    exact Subtype.val_injective
  have hi : Function.Injective (coinvariantMap i) :=
    coinvariantMap_injective D hD i₀ h₀ i hinj
  have hx : Function.Exact i.toLinearMap F.toLinearMap := by
    change Function.Exact (LinearMap.ker F.toLinearMap).subtype F.toLinearMap
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have he : LinearMap.range (coinvariantMap i) = LinearMap.ker (coinvariantMap F) :=
    (LinearMap.exact_iff.mp (coinvariantMap_exact D hD i₀ h₀ i F hx)).symm
  exact (LinearEquiv.ofInjective (coinvariantMap i) hi).trans (LinearEquiv.ofEq _ _ he)

@[simp] theorem coinvariantKernelEquiv_coe (F : Hom ℂ B V W)
    (x : letI : TauCeti.Comodule ℂ B (LinearMap.ker F.toLinearMap) := (RationalComodule.kernel F).instComodule
      RationalCoinvariants (C := B) (V := LinearMap.ker F.toLinearMap)) :
    (coinvariantKernelEquiv D hD i₀ h₀ F x : RationalCoinvariants (C := B) (V := V)) =
      letI : TauCeti.Comodule ℂ B (LinearMap.ker F.toLinearMap) := (RationalComodule.kernel F).instComodule
      coinvariantMap (rationalKernelInclusion F) x := rfl

end ClassicalFPP.CompactHecke
