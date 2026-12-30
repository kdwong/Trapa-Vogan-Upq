import ClassicalFPP.PairTensorCoinvariantAdjunction
import ClassicalFPP.CompactZuckermanComputation
import ClassicalFPP.PairFiniteDual
import ClassicalFPP.CompactExteriorCoinvariantDuality

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {C g ι : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  [DecidableEq ι] {P : GKCoordinates C g} [P.Presentation]
  (hC : AlgebraicPointsSeparate C) (hfull : Function.Surjective P.inclusion)
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P)

local notation "Tᵛ" => finiteDualModule hC T
local notation "Y" => tensorProduct X Tᵛ hC

private theorem reverseDualTensor_colinear :
    let c := (Y).coaction
    let d := dualHomComodule T.coaction X.coaction hC
    let f := (TensorProduct.comm ℂ X.V (Module.Dual ℂ T.V)).toLinearMap
    (f.rTensor C).comp c.coact = d.coact.comp f := by
  intro c d f
  apply colinear_of_algebraicPoints hC
  intro p x
  have h : f.comp (atPoint p c) = (atPoint p d).comp f := by
    apply TensorProduct.ext'
    intro v t
    change f (atPoint p (Y).coaction (v ⊗ₜ[ℂ] t)) =
      atPoint p (dualHomComodule T.coaction X.coaction hC) (t ⊗ₜ[ℂ] v)
    have ht : (Tᵛ).coaction = finiteDual T.coaction hC :=
      (inferInstance : P.Presentation).action_injective (action_coaction (Tᵛ))
    rw [tensorProduct_coaction, ht]
    erw [atPoint_tensor p X.coaction (finiteDual T.coaction hC),
      atPoint_tensor p (finiteDual T.coaction hC) X.coaction]
    rfl
  exact DFunLike.congr_fun h x

/-- For a full compact pair, coinvariants of the tensor with the dual of a finite-dimensional
module compute equivariant maps from that module. -/
def compactCoinvariantHomEquiv : coinvariantSpace Y ≃ₗ[ℂ] (T ⟶ X) := by
  let c := (Y).coaction
  letI := c
  let d := dualHomComodule T.coaction X.coaction hC
  let f := TensorProduct.comm ℂ X.V (Module.Dual ℂ T.V)
  exact (Submodule.quotEquivOfEq _ _ (coinvariantRelations_eq_compact hfull Y)).trans
    ((CompactHecke.coinvariantsEquivInvariants D hD i₀ h₀).trans
      ((CompactHecke.invariantLinearEquiv c d f (reverseDualTensor_colinear hC T X)).trans
        ((invariantTensorHomEquiv T.coaction X.coaction hC).trans
          (fullCompactHomEquiv hfull T X).symm)))

/-- On a representative, the compact multiplicity map averages the tensor and evaluates it. -/
theorem compactCoinvariantHomEquiv_mkQ (w : (Y).V) :
    letI := (Y).coaction
    linearMap (compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T X
        ((coinvariantRelations Y).mkQ w)) =
      dualTensorHom ℂ T.V X.V
        ((TensorProduct.comm ℂ X.V (Module.Dual ℂ T.V)) (CompactHecke.averageAtTrivial (V := (Y).V) D hD i₀ w)) :=
  rfl

theorem compactCoinvariantHomEquiv_postcomp {X' : Representations.{u} P} (a : X ⟶ X')
    (z : coinvariantSpace Y) :
    let f := (tensorRight (Tᵛ) hC).map a
    compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T X' ((coinvariantFunctor P).map f z) =
      compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T X z ≫ a := by
  intro f
  obtain ⟨w, rfl⟩ := (coinvariantRelations Y).mkQ_surjective z
  apply Representations.hom_ext
  rw [coinvariantFunctor_map_mkQ, linearMap_comp,
    compactCoinvariantHomEquiv_mkQ, compactCoinvariantHomEquiv_mkQ]
  let _ := (Y).coaction
  let _ := (tensorProduct X' (Tᵛ) hC).coaction
  let F : Hom ℂ C (Y).V (tensorProduct X' (Tᵛ) hC).V :=
    ⟨linearMap f, (morphism_intertwines f).2.symm⟩
  rw [← CompactHecke.map_averageAtTrivial D hD i₀ F w]
  let v : X.V ⊗[ℂ] Module.Dual ℂ T.V := CompactHecke.averageAtTrivial (V := (Y).V) D hD i₀ w
  change dualTensorHom ℂ T.V X'.V
      ((TensorProduct.comm ℂ X'.V (Module.Dual ℂ T.V)) ((linearMap a).rTensor (Module.Dual ℂ T.V) v)) =
    (linearMap a).comp (dualTensorHom ℂ T.V X.V
      ((TensorProduct.comm ℂ X.V (Module.Dual ℂ T.V)) v))
  clear_value v
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero]
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.comp_add, h₁, h₂]
  | tmul x φ =>
    apply LinearMap.ext
    intro t
    change φ t • linearMap a x = linearMap a (φ t • x)
    exact (map_smul (linearMap a) _ _).symm


/-- The compact multiplicity equivalence commutes with precomposition in the compact type. -/
theorem compactCoinvariantHomEquiv_precomp {T' : Representations.{u} P} [FiniteDimensional ℂ T'.V]
    (a : T ⟶ T') (z : coinvariantSpace (tensorProduct X (finiteDualModule hC T') hC)) :
    compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T X
        ((coinvariantFunctor P).map (tensorRightFactorMap hC X (finiteDualModuleMap hC a)) z) =
      a ≫ compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T' X z := by
  let Y' := tensorProduct X (finiteDualModule hC T') hC
  let f := tensorRightFactorMap hC X (finiteDualModuleMap hC a)
  change compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T X ((coinvariantFunctor P).map f z) = _
  obtain ⟨w, rfl⟩ := (coinvariantRelations Y').mkQ_surjective z
  apply Representations.hom_ext
  rw [coinvariantFunctor_map_mkQ, linearMap_comp,
    compactCoinvariantHomEquiv_mkQ, compactCoinvariantHomEquiv_mkQ]
  let _ := Y'.coaction
  let _ := (Y).coaction
  let F : Hom ℂ C Y'.V (Y).V := ⟨linearMap f, (morphism_intertwines f).2.symm⟩
  rw [← CompactHecke.map_averageAtTrivial D hD i₀ F w]
  let v : X.V ⊗[ℂ] Module.Dual ℂ T'.V := CompactHecke.averageAtTrivial (V := Y'.V) D hD i₀ w
  change dualTensorHom ℂ T.V X.V
      ((TensorProduct.comm ℂ X.V (Module.Dual ℂ T.V))
        (((linearMap a).dualMap.lTensor X.V) v)) =
    (dualTensorHom ℂ T'.V X.V
      ((TensorProduct.comm ℂ X.V (Module.Dual ℂ T'.V)) v)).comp (linearMap a)
  clear_value v
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_comp]
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_comp, h₁, h₂]
  | tmul x φ => rfl

end ClassicalFPP.Representations
