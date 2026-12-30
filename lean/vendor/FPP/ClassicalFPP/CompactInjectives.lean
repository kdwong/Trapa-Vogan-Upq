import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.CompactZuckermanComputation
import Mathlib.CategoryTheory.Abelian.Injective.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits WithConv
open scoped RingTheory.LinearMap

namespace ClassicalFPP.Representations

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- At full compact Lie algebra, normalized averaging makes every joint module injective. -/
theorem injective_of_full_compact (h : Function.Surjective P.inclusion)
    (hA : RationalComodule.AlgebraicPointsSeparate A) (l : WithConv (A →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : A) = 1) (T : Representations.{u} P) :
    Injective T := by
  constructor
  intro X Y f i _
  let Z := (linearImage i).quotientGK
  let p : Y ⟶ Z := cokernelProjection i
  obtain ⟨s, hs, hps⟩ := CompactHecke.exists_colinear_section Y.coaction Z.coaction hA l hl h₁
    (linearMap p) (morphism_intertwines p).2.symm (cokernelProjection_surjective i)
  let s' : Z ⟶ Y := ofMap s (intertwines_of_full_compact h s hs)
  have hp : s' ≫ p = 𝟙 Z := hom_ext hps
  let j : Y ⟶ Y := 𝟙 Y - p ≫ s'
  have hj : j ≫ p = 0 := by
    simp only [j, Preadditive.sub_comp, Category.id_comp, Category.assoc, hp, Category.comp_id, sub_self]
  let k := isLimitKernelOfRange p i (comp_cokernelProjection i) (injective_of_mono i)
    (ker_cokernelProjection i).symm
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' k j hj
  change r ≫ i = j at hr
  have hip : i ≫ p = 0 := comp_cokernelProjection i
  have hir : i ≫ r = 𝟙 X := (cancel_mono i).mp (by
    rw [Category.assoc, hr, Category.id_comp]
    change i ≫ j = i
    simp only [j, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hip, zero_comp, sub_zero])
  exact ⟨r ≫ f, by rw [← Category.assoc, hir, Category.id_comp]⟩

end ClassicalFPP.Representations
