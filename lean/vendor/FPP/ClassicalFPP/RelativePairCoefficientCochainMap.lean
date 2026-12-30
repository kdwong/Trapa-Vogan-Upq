import ClassicalFPP.RelativePairCohomology

noncomputable section

open CategoryTheory TauCeti.Comodule

namespace ClassicalFPP.LieCochain

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) {Y Y' : Representations.{u} P} (f : Y ⟶ Y')

local notation "Rel" => relativePairCochains H P Q hP hi hB hinc hder
local notation "e" => fun V ↦ relativePairCochainEquiv H P Q hP hi hB hinc hder V hQ
local notation "d" => fun V ↦ relativePairCochainDifferential H P Q hP hi hB hinc hder V hQ
local notation "L" => fun V ↦ relativePairCochainComplex H P Q hP hi hB hinc hder V hQ

/-- A morphism of coefficients acts on relative cochains by postcomposition. -/
def relativePairCoefficientMap (n : ℕ) : Rel Y n →ₗ[ℂ] Rel Y' n where
  toFun a := (e Y') n (((e Y) n).symm a ≫ f)
  map_add' a b := by rw [map_add, Preadditive.add_comp, map_add]
  map_smul' a b := by
    rw [map_smul, Linear.smul_comp, map_smul]
    rfl

local notation "F" => relativePairCoefficientMap H P Q hP hi hB hinc hder hQ f

theorem relativePairCoefficientMap_apply (n : ℕ) (a : Rel Y n) (v : Fin n → g) :
    (F n a).val v = Representations.linearMap f (a.val v) := by
  obtain ⟨A, rfl⟩ := ((e Y) n).surjective a
  change (((e Y') n (((e Y) n).symm ((e Y) n A) ≫ f)).val v) =
    Representations.linearMap f (((e Y) n A).val v)
  rw [LinearEquiv.symm_apply_apply, relativePairCochainEquiv_val, relativePairCochainEquiv_val,
    relativePairCochain_apply, relativePairCochain_apply, Representations.linearMap_comp]
  rfl

/-- The relative cochain complexes are functorial in the coefficient module. -/
def relativePairCoefficientCochainMap : (L Y) ⟶ (L Y') where
  f n := ModuleCat.ofHom (F n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((L Y').d i (i + 1)).hom (F i a) =
      F (i + 1) (((L Y).d i (i + 1)).hom a)
    have hd (V : Representations.{u} P) : (L V).d i (i + 1) = ModuleCat.ofHom ((d V) i) :=
      CochainComplex.of_d (fun n ↦ ModuleCat.of ℂ (Rel V n)) (fun n ↦ ModuleCat.ofHom ((d V) n)) i
    rw [hd Y', hd Y]
    obtain ⟨A, rfl⟩ := ((e Y) i).surjective a
    change (d Y') i ((e Y') i (((e Y) i).symm ((e Y) i A) ≫ f)) =
      (e Y') (i + 1) (((e Y) (i + 1)).symm ((d Y) i ((e Y) i A)) ≫ f)
    rw [LinearEquiv.symm_apply_apply, relativePairCochainEquiv_comp,
      relativePairCochainEquiv_comp, LinearEquiv.symm_apply_apply, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
omit f in
/-- Relative cochains form a functor of the coefficient module. -/
def relativePairCoefficientCochainFunctor :
    Representations.{u} P ⥤ CochainComplex (ModuleCat.{u} ℂ) ℕ where
  obj := L
  map f := relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ f
  map_id Y := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (e Y) j (((e Y) j).symm z ≫ 𝟙 Y) = z
    rw [Category.comp_id]
    exact ((e Y) j).apply_symm_apply z
  map_comp {Y Y' Y''} f g := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let e₀ := (e Y) j
    let e₁ := (e Y') j
    let e₂ := (e Y'') j
    change e₂ (e₀.symm z ≫ (f ≫ g)) = e₂ (e₁.symm (e₁ (e₀.symm z ≫ f)) ≫ g)
    rw [LinearEquiv.symm_apply_apply, Category.assoc]

end ClassicalFPP.LieCochain
