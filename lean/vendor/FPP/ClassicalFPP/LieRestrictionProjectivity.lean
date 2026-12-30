import ClassicalFPP.LieInductionQuotient
import ClassicalFPP.LieRestrictionCoinduction
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.EnvelopingTensorLift
import ClassicalFPP.RelativePBWLeft
import ClassicalFPP.RationalInductionBalancing
import ClassicalFPP.PairTensor
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "R" => UniversalEnvelopingAlgebra ℂ H
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ H.incl
local notation "CU" => EnvelopingCoaction.comodule P.adjoint hP

private theorem representationScalarTower {S V : Type*} [Ring S] [Algebra ℂ S]
    [AddCommGroup V] [Module ℂ V] (ρ : S →ₐ[ℂ] Module.End ℂ V) :
    letI := Module.compHom V ρ.toRingHom
    IsScalarTower ℂ S V := by
  let _ := Module.compHom V ρ.toRingHom
  apply IsScalarTower.of_algebraMap_smul
  intro c v
  change ρ (algebraMap ℂ S c) v = c • v
  rw [ρ.commutes]
  rfl

private theorem representationSmulComm {S V : Type*} [Ring S] [Algebra ℂ S]
    [AddCommGroup V] [Module ℂ V] (ρ : S →ₐ[ℂ] Module.End ℂ V) :
    letI := Module.compHom V ρ.toRingHom
    SMulCommClass ℂ S V := by
  let _ := Module.compHom V ρ.toRingHom
  exact ⟨fun c r v ↦ ((ρ r).map_smul c v).symm⟩

variable (V : Representations.{u} P)
local notation "T" => U ⊗[ℂ] V.V
private abbrev freeTensorCoaction : TauCeti.Comodule ℂ B T :=
  letI := CU
  letI := V.coaction
  tensor ℂ B U V.V

local notation "CT" => freeTensorCoaction P hP V

private def leftTensorAction : H →ₗ[ℂ] Module.End ℂ T :=
  (Algebra.lsmul ℂ ℂ T : U →ₐ[ℂ] Module.End ℂ T).toLinearMap.comp
    (((ι : g →ₗ⁅ℂ⁆ U).toLinearMap).comp H.incl.toLinearMap)

include hi in
private theorem leftTensorAction_point (p : B →ₐ[ℂ] ℂ) (x : H) (w : T) :
    atPoint p (CT) (leftTensorAction H P V x w) =
      leftTensorAction H P V (atPoint p Q.adjoint x) (atPoint p (CT) w) := by
  let _ := P.adjoint
  let _ := CU
  let _ := V.coaction
  let _ := CT
  let _ := tensor ℂ B U T
  let a := EnvelopingCoaction.freeAction P.adjoint hP V.coaction
  have eqv := atPoint_natural p a.toLinearMap a.map_coact ((ι (x : g)) ⊗ₜ[ℂ] w)
  rw [atPoint_tensor p (CU) (CT)] at eqv
  let j := EnvelopingCoaction.generatorHom P.adjoint hP
  have hj : atPoint p (CU) (ι (x : g)) = ι (atPoint p P.adjoint (x : g)) :=
    atPoint_natural p j.toLinearMap j.map_coact (x : g)
  have hx : atPoint p P.adjoint (x : g) = (atPoint p Q.adjoint x : g) :=
    atPoint_natural p H.incl.toLinearMap hi x
  rw [hj, hx] at eqv
  change atPoint p (CT) (EnvelopingCoaction.freeAction P.adjoint hP V.coaction
      (ι (x : g) ⊗ₜ[ℂ] w)) =
    EnvelopingCoaction.freeAction P.adjoint hP V.coaction
      (ι (atPoint p Q.adjoint x : g) ⊗ₜ[ℂ] atPoint p (CT) w) at eqv
  rw [EnvelopingCoaction.freeAction_tmul, EnvelopingCoaction.freeAction_tmul] at eqv
  exact eqv

include hi in
set_option maxHeartbeats 1450000 in
private theorem exists_averaged_tensorLift
    (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    {X Z : Representations.{u} Q} (p : X ⟶ Z) (hp : Function.Surjective (Representations.linearMap p))
    (F : T →ₗ[ℂ] Z.V)
    (hcol : (F.rTensor B).comp (CT).coact = Z.coact.comp F)
    (hF : ∀ (x : H) (w : T), F (leftTensorAction H P V x w) = Z.action x (F w)) :
    ∃ G : T →ₗ[ℂ] X.V, (Representations.linearMap p).comp G = F ∧
      (G.rTensor B).comp (CT).coact = X.coact.comp G ∧
      ∀ (x : H) (w : T), G (leftTensorAction H P V x w) = X.action x (G w) := by
  let _ : Module R U := Module.compHom U (inc).toRingHom
  let _ : IsScalarTower ℂ R U := IsScalarTower.of_algebraMap_smul (by
    intro c u
    change inc (algebraMap ℂ R c) * u = c • u
    rw [AlgHom.commutes, Algebra.smul_def])
  let _ : Module.Free R U := enveloping_free_on_left H
  let ρX := UniversalEnvelopingAlgebra.lift ℂ X.action
  let ρZ := UniversalEnvelopingAlgebra.lift ℂ Z.action
  let _ : Module R X.V := Module.compHom X.V ρX.toRingHom
  let _ : Module R Z.V := Module.compHom Z.V ρZ.toRingHom
  let _ := representationScalarTower ρX
  let _ := representationScalarTower ρZ
  let _ := representationSmulComm ρX
  let _ := representationSmulComm ρZ
  let π : X.V →ₗ[R] Z.V :=
    { toFun := Representations.linearMap p
      map_add' := (Representations.linearMap p).map_add
      map_smul' := fun r v ↦ TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul
        (Representations.linearMap p) (fun x y ↦ by
          change Representations.linearMap p (ρX (ι x) y) = ρZ (ι x) (Representations.linearMap p y)
          rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
          exact (Representations.morphism_intertwines p).1 x y) r v }
  have hF' (r : R) (u : U) (v : V.V) : F ((r • u) ⊗ₜ[ℂ] v) = r • F (u ⊗ₜ[ℂ] v) := by
    apply TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul
      (F.comp ((TensorProduct.mk ℂ U V.V).flip v)) (fun x u ↦ ?_) r u
    change F ((inc (ι x) * u) ⊗ₜ[ℂ] v) = ρZ (ι x) (F (u ⊗ₜ[ℂ] v))
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hF x (u ⊗ₜ[ℂ] v)
  obtain ⟨G, hG, hG'⟩ := exists_tensorLift π hp F hF'
  have hG'' (x : H) (w : T) : G (leftTensorAction H P V x w) = X.action x (G w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul u v =>
      have e := hG' (ι x) u v
      change G ((inc (ι x) * u) ⊗ₜ[ℂ] v) = ρX (ι x) (G (u ⊗ₜ[ℂ] v)) at e
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply] at e
      exact e
  refine ⟨CompactHecke.averageLinearMap (CT) X.coaction l G, ?_,
    CompactHecke.averageLinearMap_colinear (CT) X.coaction hB l hl G, ?_⟩
  · exact CompactHecke.averageLinearMap_lift (CT) X.coaction Z.coaction hB l h₁
      (Representations.linearMap p) F (Representations.morphism_intertwines p).2.symm hcol G hG
  · exact CompactHecke.averageLinearMap_intertwines (CT) X.coaction Q.adjoint
      (leftTensorAction H P V) X.action.toLinearMap
      (fun p ↦ leftTensorAction_point H P Q hP hi V p.ofConv)
      (fun p ↦ X.atPoint_action p.ofConv) hB l G hG''

variable (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (J : LieSubalgebra ℂ g) (PJ : GKCoordinates B J) [PJ.Presentation]
  (hJi : (J.incl.toLinearMap.rTensor B).comp PJ.adjoint.coact =
    P.adjoint.coact.comp J.incl.toLinearMap)
  (hJinc : J.incl.comp PJ.inclusion = P.inclusion)
  (hJfull : Function.Surjective PJ.inclusion)
  (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
  (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "Res" => Representations.restrictLieFunctor H.incl hinc hi
local notation "Coind" => lieCoinductionFunctor H P Q hP hi hinc
local notation "Adj" => lieCoinductionAdjunction H P Q hP hi hinc

include hder hJi hJinc hJfull hB hl h₁ in
set_option maxHeartbeats 2000000 in
/-- Rational coinduction in the Lie algebra variable preserves epimorphisms
when the common compact group admits normalized averaging. -/
theorem lieCoinduction_preservesEpimorphisms : (Coind).PreservesEpimorphisms := by
  constructor
  intro X Z p hp
  let _ := hp
  apply Representations.epi_of_surjective
  let Y := (Coind).obj Z
  let YJ := (Representations.restrictLieFunctor J.incl hJinc hJi).obj Y
  let I := RationalInduction.pairModule J P PJ YJ hP hJi hJinc hder
  obtain ⟨b, hb⟩ := RationalInduction.exists_pairInducedLift J P PJ YJ hP hJi hJinc hder
    Y LinearMap.id (fun _ _ ↦ rfl) (by
      rw [show YJ.coact = Y.coact from Representations.restrictLieFunctor_coact J.incl hJinc hJi Y]
      change ((LinearMap.id : Y.V →ₗ[ℂ] Y.V).rTensor B).comp Y.coact =
        Y.coact.comp (LinearMap.id : Y.V →ₗ[ℂ] Y.V)
      rw [LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_id])
  let e := (Adj).counit.app Z
  let f := (Res).map b ≫ e
  let _ := CU
  let _ := Y.coaction
  let _ := freeTensorCoaction P hP Y
  let _ := I.coaction
  let _ := X.coaction
  let _ := Z.coaction
  let N := compactLieInductionRelations J YJ.action
  let q : Hom ℂ B (U ⊗[ℂ] Y.V) I.V :=
    ⟨N.mkQ.restrictScalars ℂ,
      RationalInduction.projection_colinear_of_coaction J P PJ YJ hP hJi hJinc hder
        Y.coaction (Representations.inflate_coaction J.incl hJinc hJi Y)⟩
  have hq_surj : Function.Surjective q := N.mkQ_surjective
  have hq (x : g) (w : U ⊗[ℂ] Y.V) : q (ι x • w) = I.action x (q w) :=
    N.mkQ.map_smul (ι x) w
  let fRat : Hom ℂ B I.V Z.V := ⟨Representations.linearMap f, by
    have e₀ := (Representations.morphism_intertwines f).2.symm
    rw [Representations.restrictLieFunctor_coact] at e₀
    exact e₀⟩
  let F := (fRat.comp q).toLinearMap
  have hF (x : H) (w : U ⊗[ℂ] Y.V) :
      F (leftTensorAction H P Y x w) = Z.action x (F w) := by
    change Representations.linearMap f (q (ι (x : g) • w)) = Z.action x (Representations.linearMap f (q w))
    rw [hq]
    exact (Representations.morphism_intertwines f).1 x (q w)
  obtain ⟨G, hG, hGcol, hGLie⟩ := exists_averaged_tensorLift H P Q hP hi Y hB l hl h₁ p
    (Representations.surjective_of_epi p) F (fRat.comp q).map_coact hF
  have hN : N.restrictScalars ℂ ≤ LinearMap.ker G := by
    apply RationalInduction.relations_le_ker_of_balanced
    intro u x v
    obtain ⟨D, rfl⟩ := hJfull x
    have hj : (PJ.inclusion D : g) = P.inclusion D := DFunLike.congr_fun hJinc D
    have hleft (D' : AlgebraicGroupLieAlgebra ℂ B) (a : U) (y : Y.V) :
        G ((ι (P.inclusion D') * a) ⊗ₜ[ℂ] y) =
          X.action (Q.inclusion D') (G (a ⊗ₜ[ℂ] y)) := by
      have h := hGLie (Q.inclusion D') (a ⊗ₜ[ℂ] y)
      change G ((ι (Q.inclusion D' : g) * a) ⊗ₜ[ℂ] y) =
        X.action (Q.inclusion D') (G (a ⊗ₜ[ℂ] y)) at h
      rw [show (Q.inclusion D' : g) = P.inclusion D' from DFunLike.congr_fun hinc D'] at h
      exact h
    change G ((u * ι (PJ.inclusion D : g)) ⊗ₜ[ℂ] v) =
      G (u ⊗ₜ[ℂ] Y.action (PJ.inclusion D : g) v)
    rw [hj]
    exact RationalInduction.balances_tangent_of_colinear (P := P) (Q := Q) hP hder Y X G hGcol hleft D u v
  let L : I.V →ₗ[ℂ] X.V := (N.restrictScalars ℂ).liftQ G hN
  have hL (w : U ⊗[ℂ] Y.V) : L (q w) = G w := rfl
  let k : (Res).obj I ⟶ X := Representations.ofMap L (by
    constructor
    · intro x v
      obtain ⟨w, rfl⟩ := hq_surj v
      change L (I.action (x : g) (q w)) = X.action x (L (q w))
      rw [← hq, hL, hL]
      exact hGLie x w
    · rw [Representations.restrictLieFunctor_coact]
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := hq_surj v
      change X.coact (L (q w)) = L.rTensor B (I.coact (q w))
      rw [hL, ← q.map_coact_apply]
      change X.coact (G w) =
        L.rTensor B (q.toLinearMap.rTensor B ((freeTensorCoaction P hP Y).coact w))
      rw [← LinearMap.rTensor_comp_apply, show L.comp q.toLinearMap = G from LinearMap.ext hL]
      exact (LinearMap.congr_fun hGcol w).symm)
  have hk : k ≫ p = f := by
    apply Representations.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := hq_surj v
    change Representations.linearMap p (L (q w)) = F w
    rw [hL]
    exact LinearMap.congr_fun hG w
  let a := (Adj).homEquiv I X k
  have ha : a ≫ (Coind).map p = b := by
    apply ((Adj).homEquiv I Z).symm.injective
    rw [(Adj).homEquiv_naturality_right_symm, (Adj).homEquiv_counit]
    change ((Adj).homEquiv I X).symm ((Adj).homEquiv I X k) ≫ p = f
    rw [Equiv.symm_apply_apply, hk]
  intro v
  let gen := compactLieInducedGenerator J YJ.action v
  refine ⟨Representations.linearMap a gen, ?_⟩
  exact (LinearMap.congr_fun (congrArg Representations.linearMap ha) gen).trans (hb v)

include hP hder hJi hJinc hJfull hB hl h₁ in
/-- Lie restriction at fixed compact group preserves projective objects. -/
theorem restrictLie_preservesProjectiveObjects : (Res).PreservesProjectiveObjects := by
  let _ := lieCoinduction_preservesEpimorphisms H P Q hP hi hinc hder J PJ hJi hJinc hJfull hB l hl h₁
  exact Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms (Adj)

end ClassicalFPP.RationalCoinduction
