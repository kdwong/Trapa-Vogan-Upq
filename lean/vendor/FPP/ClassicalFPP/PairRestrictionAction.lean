import ClassicalFPP.BernsteinTensor
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.PairHeckeEquivariant

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "j" => tensorQuotient D hD hDfin P hP
local notation "j₀" => tensorQuotient S hS hSfin Q hQ
local notation "rightAct" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "π" => action D hD hDfin hP
local notation "π₀" => action S hS hSfin hQ
local notation "coord" => r.coordinate.toCoalgHom
local notation "pull" => CompactHecke.pullback coord

attribute [local irreducible] action rightCompactQuotient rightEnvelopingQuotient
  restrictionRightLinear ofTensor quotient

variable (Y : Representations.{u} P)

private theorem rightEnveloping_acts (a : U) (k : ℋ) (y : Y.V) :
    π Y (rightEnvelopingQuotient D hD hDfin P hP a k) y =
      π Y k (UniversalEnvelopingAlgebra.lift ℂ Y.action a y) := by
  obtain ⟨s, hs⟩ := rightEnvelopingQuotient_eq_mul D hD hDfin P hP a k
  obtain ⟨t, ht⟩ := exists_localUnit_pairAction D hD hDfin hP Y y
  let p := CompactHecke.localUnit D hD (s ∪ t)
  let A := UniversalEnvelopingAlgebra.lift ℂ Y.action a
  have he := pairAction_compact_apply D hD hDfin hP Y p y
  have hy : LinearMap.tensorComponent (p.val : WithConv (C →ₗ[ℂ] ℂ)).ofConv (Y.coact y) = y :=
    he.symm.trans (ht (s ∪ t) Finset.subset_union_right)
  calc
    _ = π Y (k * j (a ⊗ₜ[ℂ] p)) y :=
      congrArg (fun b : ℋ ↦ π Y b y) (hs (s ∪ t) Finset.subset_union_left)
    _ = π Y k (π Y (j (a ⊗ₜ[ℂ] p)) y) :=
      LinearMap.congr_fun (map_mul (π Y) k (j (a ⊗ₜ[ℂ] p))) y
    _ = _ := congrArg (π Y k) ((pairAction_tmul_apply D hD hDfin hP Y a p y).trans (congrArg A hy))

private theorem rightCompact_acts (a : WithConv (C →ₗ[ℂ] ℂ)) (k : ℋ) (y : Y.V) :
    π Y (rightCompactQuotient D hD hDfin P hP a k) y =
      π Y k (LinearMap.tensorComponent a.ofConv (Y.coact y)) := by
  let _ := Y.coaction
  let A := CompactHecke.comoduleAction (C := C) Y.V
  let y' := A a y
  obtain ⟨s, hs⟩ := rightCompactQuotient_eq_mul D hD hDfin P hP a k
  obtain ⟨t, ht⟩ := exists_localUnit_pairAction D hD hDfin hP Y y'
  let p := CompactHecke.localUnit D hD (s ∪ t)
  let f := CompactHecke.rightMul D a p
  have he := pairAction_compact_apply D hD hDfin hP Y p y'
  have hy : A p.val y' = y' := he.symm.trans (ht (s ∪ t) Finset.subset_union_right)
  calc
    _ = π Y (k * j (1 ⊗ₜ[ℂ] f)) y :=
      congrArg (fun b : ℋ ↦ π Y b y) (hs (s ∪ t) Finset.subset_union_left)
    _ = π Y k (π Y (j (1 ⊗ₜ[ℂ] f)) y) :=
      LinearMap.congr_fun (map_mul (π Y) k (j (1 ⊗ₜ[ℂ] f))) y
    _ = π Y k (A (p.val * a) y) := congrArg (π Y k) (pairAction_compact_apply D hD hDfin hP Y f y)
    _ = π Y k (A p.val y') := congrArg (π Y k) (LinearMap.congr_fun (map_mul A p.val a) y)
    _ = _ := congrArg (π Y k) hy

local notation "Y₀" => Representations.restrictCompact r Y

private def actionAt {A V : Type*} [NonUnitalRing A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    (a : A →ₙₐ[ℂ] Module.End ℂ V) (v : V) : A →ₗ[ℂ] V where
  toFun b := a b v
  map_add' b c := LinearMap.congr_fun (map_add a b c) v
  map_smul' z b := LinearMap.congr_fun (map_smul a z b) v

set_option maxHeartbeats 280000 in
private theorem restrictionRightLinear_tmul_acts (a : U) (f : CompactHecke.algebra S)
    (k : ℋ) (y : Y.V) :
    π Y (rightAct (j₀ (a ⊗ₜ[ℂ] f)) k) y =
      π Y k (π₀ Y₀ (j₀ (a ⊗ₜ[ℂ] f)) y) := by
  let y₀ : (Y₀).V := y
  let A := UniversalEnvelopingAlgebra.lift ℂ Y.action a
  let b := rightEnvelopingQuotient D hD hDfin P hP a k
  let p := pull f.val
  let v := LinearMap.tensorComponent p.ofConv (Y.coact y)
  have ht : rightAct (j₀ (a ⊗ₜ[ℂ] f)) k = rightCompactQuotient D hD hDfin P hP p b :=
    restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ a f k
  let v₀ : (Y₀).V := LinearMap.tensorComponent f.val.ofConv ((Y₀).coact y₀)
  have hy : (v₀ : Y.V) = v := by
    unfold v₀
    rw [Representations.restrictCompact_coact]
    change LinearMap.tensorComponent f.val.ofConv
      (TensorProduct.map LinearMap.id (coord).toLinearMap (Y.coact y)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  have hr : π₀ Y₀ (j₀ (a ⊗ₜ[ℂ] f)) y₀ = A v₀ :=
    pairAction_tmul_apply S hS hSfin hQ Y₀ a f y₀
  calc
    _ = π Y (rightCompactQuotient D hD hDfin P hP p b) y := congrArg (fun c : ℋ ↦ π Y c y) ht
    _ = π Y b v := rightCompact_acts D hD hDfin hP Y p b y
    _ = π Y k (A v) := rightEnveloping_acts D hD hDfin hP Y a k v
    _ = _ := congrArg (π Y k) ((congrArg A hy.symm).trans hr.symm)

/-- The right multiplier induces the ordinary restricted action on vectors. -/
theorem restrictionRightLinear_acts (a : ℋ₀) (k : ℋ) (y : Y.V) :
    π Y (rightAct a k) y = π Y k (π₀ Y₀ a y) := by
  let ev : Module.End ℂ ℋ →ₗ[ℂ] ℋ := LinearMap.applyₗ (R := ℂ) k
  let F := (actionAt (π Y) y).comp (ev.comp rightAct)
  let G : ℋ₀ →ₗ[ℂ] Y.V := (π Y k).comp (actionAt (π₀ Y₀) y)
  have h : F.comp j₀ = G.comp j₀ :=
    TensorProduct.ext' fun a f ↦ restrictionRightLinear_tmul_acts D hD hDfin S hS hSfin r hP hQ Y a f k y
  have hs : Function.Surjective j₀ :=
    (quotient_surjective S hS hSfin Q hQ).comp (ofTensor_surjective S hS hSfin Q hQ)
  obtain ⟨z, rfl⟩ := hs a
  exact LinearMap.congr_fun h z


/-- Right enveloping multiplication on the regular Hecke module acts on
ordinary vectors by the given enveloping representation. -/
theorem rightEnvelopingQuotient_action (a : U) (k : ℋ) (y : Y.V) :
    π Y (rightEnvelopingQuotient D hD hDfin P hP a k) y =
      π Y k (UniversalEnvelopingAlgebra.lift ℂ Y.action a y) :=
  rightEnveloping_acts D hD hDfin hP Y a k y

/-- Right compact convolution on the regular Hecke module acts on ordinary
vectors by contraction with their rational coaction. -/
theorem rightCompactQuotient_action (a : WithConv (C →ₗ[ℂ] ℂ)) (k : ℋ) (y : Y.V) :
    π Y (rightCompactQuotient D hD hDfin P hP a k) y =
      π Y k (LinearMap.tensorComponent a.ofConv (Y.coact y)) :=
  rightCompact_acts D hD hDfin hP Y a k y

end ClassicalFPP.PairHecke
