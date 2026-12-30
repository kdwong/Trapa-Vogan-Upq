import ClassicalFPP.RationalExteriorDuality
import ClassicalFPP.RationalInvariantHom
import ClassicalFPP.CompactCoinvariants
import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

/-- An invertible colinear map restricts to a linear equivalence of the invariants. -/
def invariantLinearEquiv {B V W : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (F : V ≃ₗ[ℂ] W) (hF : (F.toLinearMap.rTensor B).comp c.coact = d.coact.comp F.toLinearMap) :
    letI := c
    letI := d
    invariantVectors B V ≃ₗ[ℂ] invariantVectors B W := by
  letI := c
  letI := d
  have h (v : V) : F v ∈ invariantVectors B W ↔ v ∈ invariantVectors B V := by
    rw [mem_invariantVectors_iff, mem_invariantVectors_iff]
    let G := TensorProduct.congr F (LinearEquiv.refl ℂ B)
    have hG : G (c.coact v) = d.coact (F v) := LinearMap.congr_fun hF v
    have ht : G (v ⊗ₜ[ℂ] (1 : B)) = F v ⊗ₜ[ℂ] (1 : B) :=
      TensorProduct.congr_tmul F (LinearEquiv.refl ℂ B) v (1 : B)
    rw [← hG, ← ht]
    exact G.injective.eq_iff
  refine F.ofSubmodules _ _ ?_
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (h v).mpr hv
  · intro hw
    refine ⟨F.symm w, (h _).mp ?_, F.apply_symm_apply w⟩
    rwa [LinearEquiv.apply_symm_apply]

end ClassicalFPP.CompactHecke

namespace ClassicalFPP.RationalComodule

open ClassicalFPP.CompactHecke

variable {B W U ι : Type*} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U) (hB : AlgebraicPointsSeparate B)

local instance compactExteriorBaseGroup (j k : ℕ) :
    AddCommGroup ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) :=
  TensorProduct.addCommGroup

local instance compactExteriorTensorGroup (j k : ℕ) :
    AddCommGroup (((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) ⊗[ℂ] U) :=
  TensorProduct.addCommGroup

local notation "Dsrc" => exteriorDeterminantSource c hB
local notation "Dco" => exteriorPowerDualComodule c hB

/-- The determinant-twisted exterior contraction identifies rational coinvariants on
the chain term with rational invariants on the cochain term, with arbitrary coefficients. -/
def exteriorCoinvariantDuality (D : ι → TauCeti.Subcoalgebra ℂ B)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B)) {j k : ℕ}
    (hm : Module.finrank ℂ W = j + k) :
    letI := Dsrc j k
    letI := Dco k
    letI := d
    letI := tensor ℂ B ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) U
    letI := tensor ℂ B (Module.Dual ℂ (⋀[ℂ]^k W)) U
    RationalCoinvariants (C := B) (V := ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) ⊗[ℂ] U) ≃ₗ[ℂ]
      invariantVectors B ((Module.Dual ℂ (⋀[ℂ]^k W)) ⊗[ℂ] U) := by
  letI := Dsrc j k
  letI := Dco k
  letI := d
  let c₁ := tensor ℂ B ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) U
  let c₂ := tensor ℂ B (Module.Dual ℂ (⋀[ℂ]^k W)) U
  let F : Hom ℂ B ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) (Module.Dual ℂ (⋀[ℂ]^k W)) :=
    ⟨(exteriorDeterminantDuality hm).toLinearMap, exteriorDeterminantDuality_colinear c hB hm⟩
  let e := TensorProduct.congr (exteriorDeterminantDuality hm) (LinearEquiv.refl ℂ U)
  have he : (e.toLinearMap.rTensor B).comp c₁.coact = c₂.coact.comp e.toLinearMap :=
    (Hom.tensorMap F (Hom.id ℂ B U)).map_coact
  letI := c₁
  exact (coinvariantsEquivInvariants D hD i₀ h₀).trans
    (invariantLinearEquiv
      (V := ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) ⊗[ℂ] U)
      (W := Module.Dual ℂ (⋀[ℂ]^k W) ⊗[ℂ] U) c₁ c₂ e he)

/-- Complementary exterior contraction identifies the rational coinvariants of the
determinant-twisted term with the equivariant maps on the complementary exterior power. -/
def exteriorCoinvariantHomEquiv (D : ι → TauCeti.Subcoalgebra ℂ B)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B)) {j k : ℕ}
    (hm : Module.finrank ℂ W = j + k) :
    letI := Dsrc j k
    letI := exteriorPowerComodule c k
    letI := d
    letI := tensor ℂ B ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) U
    RationalCoinvariants (C := B) (V := ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) ⊗[ℂ] U) ≃ₗ[ℂ]
      Hom ℂ B (⋀[ℂ]^k W) U := by
  letI : FiniteDimensional ℂ (⋀[ℂ]^k W) :=
    Module.Finite.of_basis ((Module.finBasis ℂ W).exteriorPower k)
  exact (exteriorCoinvariantDuality c d hB D hD i₀ h₀ hm).trans
    (invariantTensorHomEquiv (exteriorPowerComodule c k) d hB)


/-- On representatives, the complementary map is exterior contraction after averaging. -/
theorem exteriorCoinvariantHomEquiv_mkQ (D : ι → TauCeti.Subcoalgebra ℂ B)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B)) {j k : ℕ}
    (hm : Module.finrank ℂ W = j + k)
    (z : ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) ⊗[ℂ] U) :
    letI := Dsrc j k
    letI := exteriorPowerComodule c k
    letI := d
    letI := tensor ℂ B ((⋀[ℂ]^j W) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^(j + k) W)) U
    (exteriorCoinvariantHomEquiv c d hB D hD i₀ h₀ hm
      ((coinvariantRelations B _).mkQ z)).toLinearMap =
      dualTensorHom ℂ (⋀[ℂ]^k W) U
        (TensorProduct.congr (exteriorDeterminantDuality hm) (LinearEquiv.refl ℂ U)
          (averageAtTrivial D hD i₀ z)) := rfl


end ClassicalFPP.RationalComodule
