import ClassicalFPP.PairCoordinateTransport

/-! Restriction in a commutative square and equivalences of pairs. -/

noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates B g) (Q : GKCoordinates C h)
  (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g)

variable
  (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
    j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
  (hadj : ∀ (k : C →ₐ[ℂ] ℂ) (z : h),
    j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z))
  (hC : AlgebraicPointsSeparate C)

variable [R : P.Presentation] [S : Q.Presentation]

section CompactSquare

variable {B' C' : Type u} [CommRing B'] [HopfAlgebra ℂ B']
  [CommRing C'] [HopfAlgebra ℂ C']
  {P' : GKCoordinates B' g} [P'.Presentation] {Q' : GKCoordinates C' h} [Q'.Presentation]
  (r : GKCoordinates.CompactRestriction P P') (s : GKCoordinates.CompactRestriction Q Q')
  (ψ : B' →ₐc[ℂ] C') (hφ : ψ.comp r.coordinate = s.coordinate.comp φ)

section CoordinateIdentities
omit R S [P'.Presentation] [Q'.Presentation]

include hinc hφ in
theorem compactSquare_transport_inclusion (D : AlgebraicGroupLieAlgebra ℂ C') :
    j (Q'.inclusion D) = P'.inclusion (coordinateTangentMap ψ D) := by
  have hr : coordinateTangentMap r.coordinate = r.tangent := by
    apply LieHom.ext
    intro D
    apply tangentFunctional_injective
    exact (coordinateTangentMap_functional r.coordinate D).trans (r.tangent_eq D)
  have hs : coordinateTangentMap s.coordinate = s.tangent := by
    apply LieHom.ext
    intro D
    apply tangentFunctional_injective
    exact (coordinateTangentMap_functional s.coordinate D).trans (s.tangent_eq D)
  rw [r.inclusion_eq, s.inclusion_eq, LieHom.comp_apply, LieHom.comp_apply, hinc, ← hr, ← hs]
  congr 1
  change ((coordinateTangentMap φ).comp (coordinateTangentMap s.coordinate)) D =
    ((coordinateTangentMap r.coordinate).comp (coordinateTangentMap ψ)) D
  rw [← coordinateTangentMap_comp, ← coordinateTangentMap_comp, hφ]

include hφ in
private theorem compactSquare_transport_point (p : C' →ₐ[ℂ] ℂ) :
    (p.comp s.coordinate.toAlgHom).comp φ.toAlgHom =
      (p.comp ψ.toAlgHom).comp r.coordinate.toAlgHom := by
  apply AlgHom.ext
  intro a
  change p ((s.coordinate.comp φ) a) = p ((ψ.comp r.coordinate) a)
  exact congrArg (fun f : B →ₐc[ℂ] C' ↦ p (f a)) hφ.symm

include hadj hφ in
theorem compactSquare_transport_adjoint (p : C' →ₐ[ℂ] ℂ) (x : h) :
    j (atPoint p Q'.adjoint x) = atPoint (p.comp ψ.toAlgHom) P'.adjoint (j x) := by
  have hr : P'.adjoint = corestrictRationalComodule r.coordinate.toCoalgHom P.adjoint :=
    TauCeti.Comodule.ext r.adjoint_eq
  have hs : Q'.adjoint = corestrictRationalComodule s.coordinate.toCoalgHom Q.adjoint :=
    TauCeti.Comodule.ext s.adjoint_eq
  rw [hr, hs, pairCoordinate_corestrict_atPoint, hadj, pairCoordinate_corestrict_atPoint,
    compactSquare_transport_point P Q φ r s ψ hφ]

end CoordinateIdentities

include hφ in
/-- The two transports of an actual compact restriction agree on the
original vector space and commute with every morphism. -/
def pairTransportCompactSquare (hC' : AlgebraicPointsSeparate C')
    (hinc' : ∀ D : AlgebraicGroupLieAlgebra ℂ C',
      j (Q'.inclusion D) = P'.inclusion (coordinateTangentMap ψ D))
    (hadj' : ∀ (p : C' →ₐ[ℂ] ℂ) (x : h),
      j (atPoint p Q'.adjoint x) = atPoint (p.comp ψ.toAlgHom) P'.adjoint (j x)) :
    pairCoordinateTransportFunctor P Q φ j hinc hadj hC ⋙ Representations.restrictCompactFunctor s ≅
      Representations.restrictCompactFunctor r ⋙
        pairCoordinateTransportFunctor P' Q' ψ j hinc' hadj' hC' :=
  NatIso.ofComponents (fun X ↦ by
    let Y := Representations.restrictCompact s (pairCoordinateTransport P Q φ j hinc hadj hC X)
    let Z := pairCoordinateTransport P' Q' ψ j hinc' hadj' hC' (Representations.restrictCompact r X)
    have he (p : C' →ₐ[ℂ] ℂ) (x : X.V) :
        atPoint p Y.coaction x = atPoint p Z.coaction x := by
      unfold Y Z
      rw [restrictCompact_corestrict, pairCoordinateTransport_coaction,
        pairCoordinateTransport_coaction, restrictCompact_corestrict]
      simp only [pairCoordinate_corestrict_atPoint, compactSquare_transport_point P Q φ r s ψ hφ]
      rfl
    exact Representations.isoOfLinearEquiv (X := Y) (Y := Z) (LinearEquiv.refl ℂ X.V)
      ⟨fun _ _ ↦ rfl, (colinear_of_algebraicPoints hC' (c := Y.coaction) (d := Z.coaction)
        LinearMap.id he).symm⟩)
    (fun _ ↦ Representations.hom_ext rfl)

end CompactSquare

section InverseTransport

variable {ψ : C →ₐc[ℂ] B} {i : g →ₗ⁅ℂ⁆ h}
  (hinc' : ∀ t : AlgebraicGroupLieAlgebra ℂ B,
    i (P.inclusion t) = Q.inclusion (coordinateTangentMap ψ t))
  (hadj' : ∀ (k : B →ₐ[ℂ] ℂ) (x : g),
    i (atPoint k P.adjoint x) = atPoint (k.comp ψ.toAlgHom) Q.adjoint (i x))
  (hB : AlgebraicPointsSeparate B)

/-- Transport through inverse maps gives the identity on the original
module, with the identity linear map on every object. -/
def pairCoordinateTransportCompIso (hφ : ψ.comp φ = BialgHom.id ℂ B)
    (hj : j.comp i = LieHom.id) :
    pairCoordinateTransportFunctor P Q φ j hinc hadj hC ⋙
      pairCoordinateTransportFunctor Q P ψ i hinc' hadj' hB ≅ 𝟭 (Representations.{u} P) :=
  NatIso.ofComponents (fun X ↦ by
    let Y := (pairCoordinateTransportFunctor P Q φ j hinc hadj hC).obj X
    let Z := (pairCoordinateTransportFunctor Q P ψ i hinc' hadj' hB).obj Y
    have hLie (x : g) (v : X.V) : Z.action x v = X.action x v := by
      change X.action (j (i x)) v = X.action x v
      rw [show j (i x) = x from DFunLike.congr_fun hj x]
    have hPoint (p : B →ₐ[ℂ] ℂ) (v : X.V) : atPoint p Z.coaction v = atPoint p X.coaction v := by
      change atPoint p (pairCoordinateTransport Q P ψ i hinc' hadj' hB
        (pairCoordinateTransport P Q φ j hinc hadj hC X)).coaction v = _
      rw [pairCoordinateTransport_coaction, pairCoordinateTransport_coaction]
      rw [pairCoordinate_corestrict_atPoint, pairCoordinate_corestrict_atPoint]
      have h : (p.comp ψ.toAlgHom).comp φ.toAlgHom = p := by
        ext a
        change p (ψ (φ a)) = p a
        rw [show ψ (φ a) = a from DFunLike.congr_fun hφ a]
      rw [h]
      rfl
    let f : Z ⟶ X := Representations.ofMap LinearMap.id
      ⟨hLie, (colinear_of_algebraicPoints hB (c := Z.coaction) (d := X.coaction)
        LinearMap.id hPoint).symm⟩
    let g : X ⟶ Z := Representations.ofMap LinearMap.id
      ⟨fun x v ↦ (hLie x v).symm, (colinear_of_algebraicPoints hB
        (c := X.coaction) (d := Z.coaction) LinearMap.id fun p v ↦ (hPoint p v).symm).symm⟩
    exact ⟨f, g, Representations.hom_ext rfl, Representations.hom_ext rfl⟩)
    (fun a ↦ Representations.hom_ext (by rfl))

/-- Inverse coordinate and Lie isomorphisms induce an equivalence of
the full algebraic-pair categories. -/
def pairCoordinateTransportEquivalence
    (hφ : ψ.comp φ = BialgHom.id ℂ B) (hψ : φ.comp ψ = BialgHom.id ℂ C)
    (hj : j.comp i = LieHom.id) (hi : i.comp j = LieHom.id) :
    Representations.{u} P ≌ Representations.{u} Q where
  functor := pairCoordinateTransportFunctor P Q φ j hinc hadj hC
  inverse := pairCoordinateTransportFunctor Q P ψ i hinc' hadj' hB
  unitIso := (pairCoordinateTransportCompIso P Q φ j hinc hadj hC hinc' hadj' hB hφ hj).symm
  counitIso := pairCoordinateTransportCompIso Q P ψ i hinc' hadj' hB hinc hadj hC hψ hi
  functor_unitIso_comp X := Representations.hom_ext (by rfl)

end InverseTransport

/-- A coordinate bialgebra equivalence and a compatible Lie equivalence
give inverse transports. The inverse compatibility is forced by the
forward compatibility on the tangent inclusion and the adjoint action. -/
def pairCoordinateEquivalenceOfIso (a : B ≃ₐc[ℂ] C) (b : h ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ t : AlgebraicGroupLieAlgebra ℂ C,
      b (Q.inclusion t) = P.inclusion (coordinateTangentMap a.toBialgHom t))
    (ha : ∀ (p : C →ₐ[ℂ] ℂ) (x : h),
      b (atPoint p Q.adjoint x) = atPoint (p.comp a.toAlgEquiv.toAlgHom) P.adjoint (b x)) :
    Representations.{u} P ≌ Representations.{u} Q := by
  let f := a.toBialgHom
  let q := a.symm.toBialgHom
  have hf : q.comp f = BialgHom.id ℂ B := DFunLike.ext _ _ a.symm_apply_apply
  have hq : f.comp q = BialgHom.id ℂ C := DFunLike.ext _ _ a.apply_symm_apply
  have ht (t : AlgebraicGroupLieAlgebra ℂ B) :
      coordinateTangentMap f (coordinateTangentMap q t) = t := by
    change ((coordinateTangentMap f).comp (coordinateTangentMap q)) t = t
    rw [← coordinateTangentMap_comp, hf, coordinateTangentMap_id]
    rfl
  have hi' (t : AlgebraicGroupLieAlgebra ℂ B) :
      b.symm (P.inclusion t) = Q.inclusion (coordinateTangentMap q t) := by
    apply b.injective
    change b (b.symm (P.inclusion t)) = b (Q.inclusion (coordinateTangentMap q t))
    rw [LieEquiv.apply_symm_apply, hi, ht]
  have ha' (p : B →ₐ[ℂ] ℂ) (x : g) :
      b.symm (atPoint p P.adjoint x) = atPoint (p.comp q.toAlgHom) Q.adjoint (b.symm x) := by
    apply b.injective
    change b (b.symm (atPoint p P.adjoint x)) =
      b (atPoint (p.comp q.toAlgHom) Q.adjoint (b.symm x))
    rw [LieEquiv.apply_symm_apply, ha, LieEquiv.apply_symm_apply]
    have he : (p.comp q.toAlgHom).comp a.toAlgEquiv.toAlgHom = p :=
      AlgHom.ext fun y ↦ congrArg p (a.symm_apply_apply y)
    rw [he]
  have hB : AlgebraicPointsSeparate B := by
    intro x y hxy
    apply a.injective
    exact hC _ _ fun p ↦ hxy (p.comp f.toAlgHom)
  exact pairCoordinateTransportEquivalence P Q f b.toLieHom hi ha hC hi' ha' hB hf hq
    (LieHom.ext fun _ ↦ b.apply_symm_apply _) (LieHom.ext fun _ ↦ b.symm_apply_apply _)

/-- Injective coordinate transport and surjective Lie pullback preserve
irreducibility of the actual algebraic-joint module. -/
theorem pairCoordinateTransport_irreducible
    (X : Representations.{u} P) (hX : X.IsIrreducible)
    (hφ : Function.Injective φ) (hj : Function.Surjective j) :
    (pairCoordinateTransport P Q φ j hinc hadj hC X).IsIrreducible := by
  unfold Representations.IsIrreducible
  rw [pairCoordinateTransport_coaction]
  letI := X.coaction
  letI := corestrictRationalComodule φ.toCoalgHom X.coaction
  let E := corestrictSubcomoduleOrderIso φ.toCoalgHom hφ X.coaction
  refine ⟨hX.1, ?_⟩
  intro S hS
  let T := E.symm S
  have ht : ∀ x v, v ∈ T → X.action x v ∈ T := by
    intro x v hv
    obtain ⟨z, rfl⟩ := hj x
    exact hS z v hv
  rcases hX.2 T ht with hbot | htop
  · exact Or.inl ((E.apply_symm_apply S).symm.trans ((congrArg E hbot).trans E.map_bot))
  · exact Or.inr ((E.apply_symm_apply S).symm.trans ((congrArg E htop).trans E.map_top))

end ClassicalFPP.SectionFour
