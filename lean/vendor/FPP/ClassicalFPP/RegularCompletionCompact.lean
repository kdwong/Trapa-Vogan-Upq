import ClassicalFPP.RegularCompletionEvaluation
import ClassicalFPP.CompactRegularDensity

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

variable {C ι V W : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
  [DecidableEq ι] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  [cV : TauCeti.Comodule ℂ C V]
  (a : WithConv (C →ₗ[ℂ] ℂ) →ₙₐ[ℂ] Module.End ℂ W)
  (L : V →ₗ[ℂ] W)

include hD in
/-- A compact-Hecke intertwiner from a rational comodule intertwines every
convolution functional when the target has an extending full-dual action. -/
theorem full_action_of_compact
    (hcompact : ∀ (k : algebra D) (v : V),
      L (comoduleAction (C := C) V (k : WithConv (C →ₗ[ℂ] ℂ)) v) = a (k : WithConv (C →ₗ[ℂ] ℂ)) (L v)) :
    ∀ (f : WithConv (C →ₗ[ℂ] ℂ)) (v : V), L (comoduleAction V f v) = a f (L v) := by
  intro f v
  let b := comoduleAction (C := C) V
  obtain ⟨s, hs⟩ := exists_localUnit_action D hD v
  let e : algebra D := localUnit D hD s
  let q : algebra D := ⟨f * (e : WithConv (C →ₗ[ℂ] ℂ)),
    e.property.elim fun t ht ↦ ⟨t, ht.mul_left D f⟩⟩
  have hv : b (e : WithConv (C →ₗ[ℂ] ℂ)) v = v := hs s (Finset.Subset.refl s)
  have hw : a (e : WithConv (C →ₗ[ℂ] ℂ)) (L v) = L v :=
    (hcompact e v).symm.trans (congrArg L hv)
  calc
    L (b f v) = L (b f (b (e : WithConv (C →ₗ[ℂ] ℂ)) v)) := congrArg (fun w ↦ L (b f w)) hv.symm
    _ = L (b (f * (e : WithConv (C →ₗ[ℂ] ℂ))) v) :=
      congrArg L (LinearMap.congr_fun (map_mul b f (e : WithConv (C →ₗ[ℂ] ℂ))) v).symm
    _ = a (q : WithConv (C →ₗ[ℂ] ℂ)) (L v) := hcompact q v
    _ = a f (a (e : WithConv (C →ₗ[ℂ] ℂ)) (L v)) :=
      LinearMap.congr_fun (map_mul a f (e : WithConv (C →ₗ[ℂ] ℂ))) (L v)
    _ = a f (L v) := congrArg (a f) hw

end ClassicalFPP.CompactHecke


namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hC : AlgebraicPointsSeparate C)

local notation "ℋ" => algebra D hD hfin P hP
local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "hr" => CompactHecke.compactRegularCoaction D hD hfin
local notation "E" => CompactHecke.regularDensityEquiv D hD hfin i₀ h₀



local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "π" => tensorQuotient D hD hfin P hP
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

/-- Evaluation of the full compact convolution action. -/
theorem regularCompletionCompactAction_apply (X : Representations.{u} P)
    (f : C⋆) (F : RegularCompletion D hD hfin hP X) (h : ℋ) :
    (regularCompletionCompactAction (P := P) D hD hfin hP X f F).val h =
      F.val (rightCompactQuotient D hD hfin P hP f h) := rfl

include i₀ h₀ in
set_option maxHeartbeats 400000 in
/-- For a fixed Hecke element, right convolution is represented by an algebraic tensor. -/
theorem rightCompactQuotient_represented (h : ℋ) :
    ∃ z : ℋ ⊗[ℂ] C, ∀ f : C⋆,
      rightCompactQuotient D hD hfin P hP f h =
        LinearMap.tensorComponent f.ofConv z := by
  have hπ : Function.Surjective (π) :=
    (quotient_surjective D hD hfin P hP).comp (ofTensor_surjective D hD hfin P hP)
  obtain ⟨w, rfl⟩ := hπ h
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, fun f ↦ by simp only [map_zero]⟩
  | add w v hw hv =>
    obtain ⟨z, hz⟩ := hw
    obtain ⟨t, ht⟩ := hv
    refine ⟨z + t, fun f ↦ ?_⟩
    simpa only [map_add] using congrArg₂ (fun a b : ℋ ↦ a + b) (hz f) (ht f)
  | tmul w k =>
    let a : C := (E).symm k
    let L : C →ₗ[ℂ] ℋ :=
      (π).comp (((TensorProduct.mk ℂ U ℛ) w).comp (E).toLinearMap)
    refine ⟨TensorProduct.map L LinearMap.id
      (TensorProduct.comm ℂ C C (Coalgebra.comul a)), fun f ↦ ?_⟩
    have ha : (E) a = k := (E).apply_symm_apply k
    have hk : CompactHecke.rightMul D f k =
        (E) (LinearMap.tensorComponent f.ofConv
          (TensorProduct.comm ℂ C C (Coalgebra.comul a))) := by
      apply Subtype.ext
      exact (congrArg (fun q : ℛ ↦ (q : C⋆) * f) ha).symm.trans
        (CompactHecke.regularDensityEquiv_rightConvolution D hD hfin i₀ h₀ f a).symm
    calc
      _ = (π) (w ⊗ₜ[ℂ] CompactHecke.rightMul D f k) :=
        rightCompactQuotient_tmul D hD hfin P hP f w k
      _ = (π) (w ⊗ₜ[ℂ] (E) (LinearMap.tensorComponent f.ofConv
          (TensorProduct.comm ℂ C C (Coalgebra.comul a)))) :=
        congrArg (fun q : ℛ ↦ (π) (w ⊗ₜ[ℂ] q)) hk
      _ = _ := by
        rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
        rfl

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

include i₀ h₀ in
set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
/-- For maps into regular completion, equivariance at separating algebraic
points implies equivariance for the full convolution dual. -/
theorem regularCompletion_point_intertwines_convolution
    (r : C →ₗc[ℂ] B) (hB : AlgebraicPointsSeparate B)
    (X : Representations.{u} P) (cV : TauCeti.Comodule ℂ B V)
    (L : V →ₗ[ℂ] RegularCompletion D hD hfin hP X)
    (hpoints : ∀ (p : B →ₐ[ℂ] ℂ) (v : V),
      L (atPoint p cV v) =
        regularCompletionCompactAction (P := P) D hD hfin hP X
          (CompactHecke.pullback r (toConv p.toLinearMap)) (L v)) :
    letI := cV
    ∀ (f : WithConv (B →ₗ[ℂ] ℂ)) (v : V),
      L (CompactHecke.comoduleAction V f v) =
        regularCompletionCompactAction (P := P) D hD hfin hP X (CompactHecke.pullback r f) (L v) := by
  let _ := cV
  intro f v
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  have erep := rightCompactQuotient_represented (P := P) D hD hfin i₀ h₀ hP h
  let z := erep.choose
  have hz := erep.choose_spec
  let evh : RegularCompletion D hD hfin hP X →ₗ[ℂ] X.V :=
    (LinearMap.applyₗ (R := ℂ) h).comp (RegularCompletion D hD hfin hP X).subtype
  let ℓ := evh.comp L
  have ht : ℓ.rTensor B (cV.coact v) =
      TensorProduct.map (L v).val r.toLinearMap z := by
    apply tensor_eq_of_algebraicPoints hB
    intro p
    simp only [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
    change ℓ (atPoint p cV v) =
      (L v).val (LinearMap.tensorComponent
        (CompactHecke.pullback r (toConv p.toLinearMap)).ofConv z)
    have hp := congrArg (fun F : RegularCompletion D hD hfin hP X ↦ F.val h) (hpoints p v)
    exact hp.trans ((regularCompletionCompactAction_apply (P := P) D hD hfin hP X
      (CompactHecke.pullback r (toConv p.toLinearMap)) (L v) h).trans
        (congrArg (L v).val (hz _)))
  have hf := congrArg (LinearMap.tensorComponent f.ofConv) ht
  have heq : (L (CompactHecke.comoduleAction V f v)).val h =
      (L v).val (LinearMap.tensorComponent (CompactHecke.pullback r f).ofConv z) := by
    change ℓ (LinearMap.tensorComponent f.ofConv (cV.coact v)) =
      (L v).val (LinearMap.tensorComponent (f.ofConv.comp r.toLinearMap) z)
    simpa only [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id] using hf
  exact heq.trans ((congrArg (L v).val (hz (CompactHecke.pullback r f))).symm.trans
    (regularCompletionCompactAction_apply (P := P) D hD hfin hP X
      (CompactHecke.pullback r f) (L v) h).symm)

end ClassicalFPP.PairHecke
