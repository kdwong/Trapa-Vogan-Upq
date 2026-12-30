import ClassicalFPP.CompactMultiplicityCoinvariants
import ClassicalFPP.PairTensorCoherence
import ClassicalFPP.PairTensorHomFunctor
import ClassicalFPP.BernsteinCompactIncoming

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] (hC : AlgebraicPointsSeparate C)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

/-- The inverse tensor–Hom correspondence is evaluation on pure tensors. -/
theorem tensorDualUntranspose_tmul {X Y : Representations.{u} P}
    (f : X ⟶ (tensorRight (finiteDualModule hC T) hC).obj Y) (x : X.V) (t : T.V) :
    linearMap (((tensorDualAdjunction hC T).homEquiv X Y).symm f) (x ⊗ₜ[ℂ] t) =
      tensorDualEval hC T Y (linearMap f x) t := by
  rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

variable (U : Representations.{u} P) [FiniteDimensional ℂ U.V]

local notation "GT" => tensorRight (finiteDualModule hC T) hC
local notation "GU" => tensorRight (finiteDualModule hC U) hC
local notation "TU" => tensorProduct T U hC
local notation "d" => tensorDualCompIso hC T U

local instance compactCoinvariantTensorFinite : FiniteDimensional ℂ (TU).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The composite tensor comparison gives successive evaluations on the two factors. -/
theorem tensorDualCompIso_eval (V : Representations.{u} P) (z : (((GU) ⋙ (GT)).obj V).V)
    (t : T.V) (u : U.V) :
    tensorDualEval hC (TU) V (linearMap ((d).hom.app V) z) (t ⊗ₜ[ℂ] u) =
      tensorDualEval hC U V (tensorDualEval hC T ((GU).obj V) z t) u := by
  let X := ((GU) ⋙ (GT)).obj V
  let a := tensorDualAdjunction hC T
  let b := tensorDualAdjunction hC U
  let c := tensorDualAdjunction hC (TU)
  let e := tensorRightAssocIso hC T U
  let A := (a.comp b).ofNatIsoLeft e
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app A c V
  rw [← Adjunction.homEquiv_symm_id A V] at h
  dsimp only [A] at h
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv] at h
  have h' : (c.homEquiv X V).symm ((d).hom.app V) =
      e.inv.app X ≫ (b.homEquiv (tensorProduct X T hC) V).symm
        ((a.homEquiv X ((GU).obj V)).symm (𝟙 X)) := h
  have h'' := congrArg
    (fun f : tensorProduct X (TU) hC ⟶ V ↦ linearMap f (z ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] u))) h'
  change linearMap ((c.homEquiv X V).symm ((d).hom.app V)) (z ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] u)) =
      linearMap ((b.homEquiv (tensorProduct X T hC) V).symm ((a.homEquiv X ((GU).obj V)).symm (𝟙 X)))
        ((z ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u) at h''
  rw [tensorDualUntranspose_tmul, tensorDualUntranspose_tmul, tensorDualUntranspose_tmul] at h''
  exact h''

variable {ι : Type u} [DecidableEq ι] (hfull : Function.Surjective P.inclusion)
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact coinvariant computation of equivariant Hom respects tensor transposition. -/
theorem compactCoinvariantHomEquiv_tensor (V : Representations.{u} P)
    (w : coinvariantSpace (((GU) ⋙ (GT)).obj V)) :
    (tensorDualAdjunction hC U).homEquiv T V
        (compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ (TU) V
          ((coinvariantFunctor P).map ((d).hom.app V) w)) =
      compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T ((GU).obj V) w := by
  let X := ((GU) ⋙ (GT)).obj V
  let Y := tensorProduct V (finiteDualModule hC (TU)) hC
  let f : X ⟶ Y := (d).hom.app V
  let b := tensorDualAdjunction hC U
  apply (b.homEquiv T V).symm.injective
  rw [Equiv.symm_apply_apply]
  obtain ⟨z, rfl⟩ := (coinvariantRelations X).mkQ_surjective w
  apply hom_ext
  apply TensorProduct.ext'
  intro t u
  change linearMap (compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ (TU) V
      (((coinvariantFunctor P).map f).hom ((coinvariantRelations X).mkQ z))) (t ⊗ₜ[ℂ] u) =
    linearMap ((b.homEquiv T V).symm (compactCoinvariantHomEquiv hC hfull D hD i₀ h₀
      T ((GU).obj V) ((coinvariantRelations X).mkQ z))) (t ⊗ₜ[ℂ] u)
  rw [coinvariantFunctor_map_mkQ, tensorDualUntranspose_tmul,
    compactCoinvariantHomEquiv_mkQ]
  erw [compactCoinvariantHomEquiv_mkQ hC hfull D hD i₀ h₀ T ((GU).obj V) z]
  let _ := X.coaction
  let _ := ((GT).obj ((GU).obj V)).coaction
  let _ := Y.coaction
  let F : Hom ℂ C X.V Y.V := ⟨linearMap f, (morphism_intertwines f).2.symm⟩
  change tensorDualEval hC (TU) V (CompactHecke.averageAtTrivial D hD i₀ (F z)) (t ⊗ₜ[ℂ] u) =
    tensorDualEval hC U V
      (tensorDualEval hC T ((GU).obj V) (CompactHecke.averageAtTrivial D hD i₀ z) t) u
  let z₀ : X.V := CompactHecke.averageAtTrivial D hD i₀ z
  have hF : CompactHecke.averageAtTrivial D hD i₀ (F z) = F z₀ :=
    (CompactHecke.map_averageAtTrivial D hD i₀ F z).symm
  have hEval := congrArg (fun y : Y.V ↦ tensorDualEval hC (TU) V y (t ⊗ₜ[ℂ] u)) hF
  exact hEval.trans (tensorDualCompIso_eval hC T U V z₀ t u)

local notation "A" => compactCoinvariantHomIso hC hfull D hD i₀ h₀

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transposition on compact multiplicities agrees with the canonical
contragredient comparison on their simultaneous coinvariants. -/
theorem compactCoinvariantHomIso_tensor (V : Representations.{u} P) :
    (tensorRightHomIso hC T U).hom.app V ≫ ((A) T).inv.app ((GU).obj V) ≫
      (coinvariantFunctor P).map ((d).hom.app V) = ((A) (TU)).inv.app V := by
  let t := tensorRightHomIso hC T U
  let a := ((A) T).app ((GU).obj V)
  let b := ((A) (TU)).app V
  let q := (coinvariantFunctor P).map ((d).hom.app V)
  have h : q ≫ b.hom ≫ t.hom.app V = a.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (t.hom.app V).hom (b.hom.hom (q z)) = a.hom z
    rw [tensorRightHomIso_hom_app]
    exact compactCoinvariantHomEquiv_tensor hC T U hfull D hD i₀ h₀ V z
  change t.hom.app V ≫ a.inv ≫ q = b.inv
  apply (cancel_mono (b.hom ≫ t.hom.app V)).mp
  simp only [Category.assoc, h, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end ClassicalFPP.Representations
