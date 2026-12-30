import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.LieRestrictionInduction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

open TauCeti.Comodule

variable {C B g : Type u} [CommRing C] [Bialgebra ℂ C] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "R" => restrictCompactFunctor r
local notation "R₀" => restrictCompactFunctor s

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate restrictCompact Langlands.HarishChandra.ofActions

private theorem coactSquare {V : Type u} [AddCommGroup V] [Module ℂ V]
    {a b : C →ₗ[ℂ] B} (hab : a = b)
    {v v' : V →ₗ[ℂ] V ⊗[ℂ] C} {x y z : V →ₗ[ℂ] V ⊗[ℂ] B}
    (hx : x = (TensorProduct.map LinearMap.id b).comp v')
    (hv : v' = v)
    (hy : y = (TensorProduct.map LinearMap.id a).comp v)
    (hz : z = y) : x = z := by
  rw [hx, hv, hz, hy, hab]

include hrs in
private theorem restrictCompactLie_coact (T : Representations.{u} P) :
    (restrictCompact s ((L).obj T)).coact =
      ((L₀).obj (restrictCompact r T)).coact := by
  have h : r.coordinate.toCoalgHom.toLinearMap = s.coordinate.toCoalgHom.toLinearMap :=
    congrArg (fun f : C →ₐ[ℂ] B ↦ f.toLinearMap) hrs
  exact coactSquare (V := T.V) (v := T.coact) (v' := ((L).obj T).coact)
    (x := (restrictCompact s ((L).obj T)).coact) (y := (restrictCompact r T).coact)
    (z := ((L₀).obj (restrictCompact r T)).coact) h (restrictCompact_coact s ((L).obj T))
    (restrictLieFunctor_coact H.incl ip hp T) (restrictCompact_coact r T)
    (restrictLieFunctor_coact H.incl iq hq (restrictCompact r T))

private theorem colinearId {W : Type*} [AddCommGroup W] [Module ℂ W]
    {b c : W →ₗ[ℂ] W ⊗[ℂ] B} (h : b = c) :
    c.comp (LinearMap.id : Module.End ℂ W) =
      (TensorProduct.map (LinearMap.id : Module.End ℂ W) (LinearMap.id : Module.End ℂ B)).comp b := by
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id, h]

/-- Form a pair isomorphism from inverse linear intertwiners. -/
private def inverseIntertwiners {C₁ G : Type u} [CommRing C₁] [Bialgebra ℂ C₁]
    [LieRing G] [LieAlgebra ℂ G] {U : GKCoordinates C₁ G} [U.Presentation]
    (X Y : Representations.{u} U)
    (i : X.V →ₗ[ℂ] Y.V) (j : Y.V →ₗ[ℂ] X.V)
    (hi : X.Intertwines Y i) (hj : Y.Intertwines X j)
    (h : j.comp i = LinearMap.id) (h' : i.comp j = LinearMap.id) : X ≅ Y :=
  ⟨ofMap i hi,ofMap j hj,hom_ext h,hom_ext h'⟩

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compact restriction and Lie restriction commute on the underlying space. -/
def restrictCompactLieIsoApp (T : Representations.{u} P) :
    ((L) ⋙ (R₀)).obj T ≅ ((R) ⋙ (L₀)).obj T := by
  let X := restrictCompact s ((L).obj T)
  let Y := (L₀).obj (restrictCompact r T)
  let i := (LinearMap.id : Module.End ℂ T.V)
  have h : X.coact = Y.coact := restrictCompactLie_coact H r s hrs hp hq ip iq T
  exact inverseIntertwiners (U := Q₀) X Y i i
    ⟨fun _ _ ↦ rfl, colinearId (W := T.V) h⟩
    ⟨fun _ _ ↦ rfl, colinearId (W := T.V) h.symm⟩
    (LinearMap.id_comp i) (LinearMap.id_comp i)

end ClassicalFPP.RationalInduction
