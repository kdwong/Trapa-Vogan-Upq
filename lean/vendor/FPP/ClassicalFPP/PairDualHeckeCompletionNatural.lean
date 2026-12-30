import ClassicalFPP.PairDualHeckeCompletion
import ClassicalFPP.PairRestrictedDualFunctor
import ClassicalFPP.PairHeckeEquivariant

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped RingTheory.LinearMap DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hC : AlgebraicPointsSeparate C)

local notation "ℋ" => algebra D hD hfin P hP
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "𝒟" => fun X ↦ Representations.restrictedDualModule X hC hP
local notation "ev" => fun X ↦ restrictedDualEvaluation (Representations.coaction X) hC
local notation "E" => fun X ↦ pairDualHeckeCompletionEquiv D hD hfin hP X hC
local notation "I" => compactInclusion D hD hfin P hP
local notation "π" => action D hD hfin hP

private theorem tensorComponent_natural
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)
    (F : V →ₗ[ℂ] W) (h : d.coact.comp F = (F.rTensor C).comp c.coact)
    (ell : C →ₗ[ℂ] ℂ) (v : V) :
    LinearMap.tensorComponent ell (d.coact (F v)) =
      F (LinearMap.tensorComponent ell (c.coact v)) := by
  have he := congrArg (LinearMap.tensorComponent ell) (LinearMap.congr_fun h v)
  simpa only [LinearMap.comp_apply, LinearMap.rTensor_def, LinearMap.tensorComponent_map,
    LinearMap.comp_id] using he

private theorem regular_postcomp_of_rightUnit {A V W : Type*}
    [NonUnitalRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (p : A → Module.End ℂ V) (q : A → Module.End ℂ W) (u : V →ₗ[ℂ] W)
    (F : BalancedTensor.intertwiners (NonUnitalAlgHom.lmul ℂ A) q)
    (G : BalancedTensor.intertwiners (NonUnitalAlgHom.lmul ℂ A) p)
    (k e : A) (he : k * e = k) (heq : F.val e = u (G.val e))
    (hu : u (p k (G.val e)) = q k (u (G.val e))) :
    F.val k = u (G.val k) := by
  calc
    F.val k = F.val (k * e) := congrArg F.val he.symm
    _ = q k (F.val e) := F.property k e
    _ = u (p k (G.val e)) := (congrArg (q k) heq).trans hu.symm
    _ = u (G.val (k * e)) := congrArg u (G.property k e).symm
    _ = u (G.val k) := congrArg (fun x : A ↦ u (G.val x)) he

set_option maxHeartbeats 450000 in
private theorem pairDualHeckeCompletionEquiv_natural_atCompact {X Y : Representations.{u} P}
    (f : X ⟶ Y) (φ : Module.Dual ℂ Y.V) (a : CompactHecke.algebra D) :
    (E X (φ.comp (Representations.linearMap f))).val (I a) =
      Representations.linearMap (Representations.restrictedDualPairMap hC hP f) ((E Y φ).val (I a)) := by
  apply restrictedDualEvaluation_injective X.coaction hC
  apply LinearMap.ext
  intro v
  let ell := (CompactHecke.convolutionAntipode (a : C⋆)).ofConv
  let f₀ := Representations.linearMap f
  have h := tensorComponent_natural X.coaction Y.coaction f₀
    (Representations.morphism_intertwines f).2 ell v
  have hX := LinearMap.congr_fun
    (pairDualHeckeCompletionEquiv_evaluation D hD hfin hP X hC (φ.comp f₀) a) v
  have hY := LinearMap.congr_fun
    (pairDualHeckeCompletionEquiv_evaluation D hD hfin hP Y hC φ a) (f₀ v)
  have hf := Representations.restrictedDualPairMap_evaluation hC hP f ((E Y φ).val (I a)) v
  exact hX.trans ((congrArg φ h.symm).trans (hY.symm.trans hf.symm))

set_option maxHeartbeats 400000 in
/-- Completion of the rational transpose is ordinary precomposition on full duals. -/
theorem pairDualHeckeCompletionEquiv_natural {X Y : Representations.{u} P}
    (f : X ⟶ Y) (φ : Module.Dual ℂ Y.V) (k : ℋ) :
    (E X (φ.comp (Representations.linearMap f))).val k =
      Representations.linearMap (Representations.restrictedDualPairMap hC hP f) ((E Y φ).val k) := by
  let hex := compactInclusion_rightUnit D hD hfin hP k
  let j := hex.choose
  let a := CompactHecke.localUnit D hD j
  let t := Representations.restrictedDualPairMap hC hP f
  let s := Representations.linearMap t
  let G := E Y φ
  have he : k * I a = k := hex.choose_spec j (Finset.Subset.refl j)
  have hc := pairDualHeckeCompletionEquiv_natural_atCompact D hD hfin hP hC f φ a
  have hs := (action_intertwines_iff D hD hfin hP s).2 (Representations.morphism_intertwines t) k
    (G.val (I a))
  exact regular_postcomp_of_rightUnit (π (𝒟 Y)) (π (𝒟 X)) s _ G k (I a) he hc hs

end ClassicalFPP.PairHecke
