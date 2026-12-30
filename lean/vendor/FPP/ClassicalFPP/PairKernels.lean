import ClassicalFPP.PairCategory
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP.Representations

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}

theorem mono_of_injective (f : X ⟶ Y) (hf : Function.Injective (linearMap f)) : Mono f :=
  (forgetLinear (P := P)).mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr hf)

theorem epi_of_surjective (f : X ⟶ Y) (hf : Function.Surjective (linearMap f)) : Epi f :=
  (forgetLinear (P := P)).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).mpr hf)

/-- An injective intertwiner onto the linear kernel exhibits the categorical kernel. -/
def isLimitKernelOfRange {K : Representations.{u} P} (f : X ⟶ Y) (i : K ⟶ X) (w : i ≫ f = 0)
    (hi : Function.Injective (linearMap i)) (hr : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f)) :
    IsLimit (KernelFork.ofι i w) := by
  let F := forgetLinear.{u} (P := P)
  apply isLimitOfReflects F
  refine (KernelFork.isLimitMapConeEquiv _ _).symm ?_
  let S := (ShortComplex.mk i f w).map F
  have hS : S.Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr hr
  letI : Mono S.f := (ModuleCat.mono_iff_injective _).mpr hi
  exact hS.fIsKernel

/-- A surjective intertwiner with the specified linear kernel exhibits a categorical cokernel. -/
def isColimitCokernelOfKer {D : Representations.{u} P} (f : X ⟶ Y) (p : Y ⟶ D) (w : f ≫ p = 0)
    (hp : Function.Surjective (linearMap p)) (hk : LinearMap.ker (linearMap p) = LinearMap.range (linearMap f)) :
    IsColimit (CokernelCofork.ofπ p w) := by
  let F := forgetLinear.{u} (P := P)
  apply isColimitOfReflects F
  refine (CokernelCofork.isColimitMapCoconeEquiv _ _).symm ?_
  let S := (ShortComplex.mk f p w).map F
  have hS : S.Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr hk.symm
  letI : Epi S.g := (ModuleCat.epi_iff_surjective _).mpr hp
  exact hS.gIsCokernel

abbrev linearKernel (f : X ⟶ Y) : X.StableSubmodule := stableKernel (morphism_intertwines f)

abbrev linearImage (f : X ⟶ Y) : Y.StableSubmodule := stableImage (morphism_intertwines f)

abbrev kernelInclusion (f : X ⟶ Y) : (linearKernel f).asGK ⟶ X :=
  ofMap (linearKernel f).inclusion (linearKernel f).inclusion_intertwines

abbrev cokernelProjection (f : X ⟶ Y) : Y ⟶ (linearImage f).quotientGK :=
  ofMap (linearImage f).projection (linearImage f).projection_intertwines

theorem kernelInclusion_injective (f : X ⟶ Y) : Function.Injective (linearMap (kernelInclusion f)) := by
  let _ := X.coaction
  exact Subtype.val_injective

theorem cokernelProjection_surjective (f : X ⟶ Y) : Function.Surjective (linearMap (cokernelProjection f)) := by
  let _ := Y.coaction
  exact (linearImage f).carrier.carrier.mkQ_surjective

theorem range_kernelInclusion (f : X ⟶ Y) :
    LinearMap.range (linearMap (kernelInclusion f)) = LinearMap.ker (linearMap f) := by
  let _ := X.coaction
  let _ := Y.coaction
  change LinearMap.range (LinearMap.ker (linearMap f)).subtype = _
  exact Submodule.range_subtype _

theorem ker_cokernelProjection (f : X ⟶ Y) :
    LinearMap.ker (linearMap (cokernelProjection f)) = LinearMap.range (linearMap f) := by
  let _ := X.coaction
  let _ := Y.coaction
  change LinearMap.ker (linearImage f).carrier.carrier.mkQ = _
  rw [Submodule.ker_mkQ]
  exact TauCeti.Comodule.Hom.range_toSubmodule (toComoduleHom (morphism_intertwines f))

@[simp] theorem kernelInclusion_comp (f : X ⟶ Y) : kernelInclusion f ≫ f = 0 := by
  apply hom_ext
  change (linearMap f).comp (linearMap (kernelInclusion f)) = 0
  rw [← LinearMap.range_le_ker_iff, range_kernelInclusion]

@[simp] theorem comp_cokernelProjection (f : X ⟶ Y) : f ≫ cokernelProjection f = 0 := by
  apply hom_ext
  change (linearMap (cokernelProjection f)).comp (linearMap f) = 0
  rw [← LinearMap.range_le_ker_iff, ker_cokernelProjection]

def kernelInclusion_isLimit (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kernelInclusion f) (kernelInclusion_comp f)) :=
  isLimitKernelOfRange f _ _ (kernelInclusion_injective f) (range_kernelInclusion f)

def cokernelProjection_isColimit (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (cokernelProjection f) (comp_cokernelProjection f)) :=
  isColimitCokernelOfKer f _ _ (cokernelProjection_surjective f) (ker_cokernelProjection f)

theorem injective_of_mono (f : X ⟶ Y) [Mono f] : Function.Injective (linearMap f) :=
  Langlands.HarishChandra.GK.injective f

theorem surjective_of_epi (f : X ⟶ Y) [Epi f] : Function.Surjective (linearMap f) :=
  Langlands.HarishChandra.GK.surjective f

end ClassicalFPP.Representations
