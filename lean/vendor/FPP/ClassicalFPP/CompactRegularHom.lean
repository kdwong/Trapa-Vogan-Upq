import ClassicalFPP.PairDualHeckeCompletion

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

universe u v

variable {C ι : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ C V)

local notation "ℛ" => (algebra D : Type _)
local notation "r" => NonUnitalAlgHom.lmul ℂ ℛ
local notation "cr" => compactRegularCoaction D hD hfin
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "a" => compactComoduleAction D c
local notation "M" => BalancedTensor.intertwiners (X := ℛ) (Y := V) (r) (a)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equivariant maps from the left regular compact Hecke module are the maps
of rational comodules for its left regular coaction. -/
def compactRegularHomEquiv (hC : AlgebraicPointsSeparate C) :
    letI := cr
    letI := c
    M ≃ₗ[ℂ] Hom ℂ C ℛ V := by
  let _ := cr
  let _ := c
  let A := comoduleAction (C := C) V
  refine
    { toFun := fun F ↦ ⟨F.val, ?_⟩
      invFun := fun F ↦ ⟨F.toLinearMap, ?_⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Hom.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ rfl }
  · refine @colinear_of_algebraicPoints C ℛ V inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance hC (cr) c F.val ?_
    intro p k
    obtain ⟨s, hs⟩ := compactRegular_localUnit D hD k
    let e : ℛ := localUnit D hD s
    let f : C⋆ := toConv p.toLinearMap
    let q : ℛ := ⟨f * (e : C⋆),
      e.property.elim fun t ht ↦ ⟨t, ht.mul_left D f⟩⟩
    have hk : e * k = k := hs s Finset.Subset.rfl
    have hF : (a) e (F.val k) = F.val k := (F.property e k).symm.trans (congrArg F.val hk)
    have hp : atPoint p (cr) k = q * k :=
      @rationalCoaction_component_of_fixed C ι (algebra D : Type _)
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        D hD hfin (r) (compactRegular_localUnit D hD) f q k s hk rfl
    calc
      _ = F.val (q * k) := congrArg F.val hp
      _ = (a) q (F.val k) := F.property q k
      _ = A f (A (e : C⋆) (F.val k)) :=
        LinearMap.congr_fun (map_mul A f (e : C⋆)) (F.val k)
      _ = _ := by
        change A f ((a) e (F.val k)) = A f (F.val k)
        rw [hF]
  · intro f k
    have h := congrArg (LinearMap.tensorComponent (f : C⋆).ofConv) (F.map_coact_apply k)
    change LinearMap.tensorComponent (f : C⋆).ofConv
      (TensorProduct.map F.toLinearMap LinearMap.id ((cr).coact k)) =
        (a) f (F k) at h
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id] at h
    have hf : LinearMap.tensorComponent (f : C⋆).ofConv ((cr).coact k) = f * k :=
      @rationalCoaction_component C ι (algebra D : Type _)
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        D hD hfin (r) (compactRegular_localUnit D hD) f k
    exact (congrArg F.toLinearMap hf).symm.trans h

end ClassicalFPP.CompactHecke

namespace ClassicalFPP.PairHecke

open CompactHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (X : Representations.{u} P) (hC : AlgebraicPointsSeparate C)

local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ℋ" => algebra D hD hfin P hP
local notation "cr" => CompactHecke.compactRegularCoaction D hD hfin

/-- The full regular-module completion is an equivariant Hom space from the
left regular compact comodule. -/
def regularPairCompactComoduleHomEquiv :
    letI := cr
    letI := X.coaction
    BalancedTensor.intertwiners (X := ℋ) (NonUnitalAlgHom.lmul ℂ ℋ) (action D hD hfin hP X) ≃ₗ[ℂ]
      Hom ℂ C ℛ X.V :=
  (regularCompactRestrictionEquiv D hD hfin hP X).trans
    (CompactHecke.compactRegularHomEquiv D hD hfin X.coaction hC)

end ClassicalFPP.PairHecke
