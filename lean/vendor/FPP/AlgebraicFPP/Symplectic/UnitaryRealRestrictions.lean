import AlgebraicFPP.Symplectic.UnitaryRealPoints
import ClassicalFPP.QuotientCoordinateConjugation
import SharedGK.RationalRepresentations.Points

/-! The compact Levi and its split Cartan are defined over the reals. -/

noncomputable section
open Matrix WithConv ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

private theorem stable_kernel {R S : Type} [CommRing R] [HopfAlgebra ℂ R]
    [CommRing S] [HopfAlgebra ℂ S] (γ : CoordinateConjugation R) (f : R →ₐc[ℂ] S)
    (hs : AlgebraicPointsSeparate S)
    (h : ∀ k : WithConv (S →ₐ[ℂ] ℂ), RingHom.ker f.toAlgHom.toRingHom ≤
      RingHom.ker (γ.point (pointPullback f k)).ofConv.toRingHom) (x : R) (hx : f x = 0) :
    f (γ.equiv x) = 0 := by
  apply hs
  intro k
  have he : (γ.point (pointPullback f (toConv k))).ofConv x = 0 := h (toConv k) hx
  change conj (k (f (γ.equiv x))) = 0 at he
  rw [map_zero]
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp he

private theorem block_kernel (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q)
    {k : Kpts} (h : C.blockCompactIdeal d ≤ RingHom.ker (k⁻¹).ofConv.toRingHom) :
    C.blockCompactIdeal d ≤
      RingHom.ker (F.conjugation.coordinate.point k).ofConv.toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,j,hij,rfl⟩
  have he : (k⁻¹).ofConv (C.compactCoordinateMatrix j i) = 0 :=
    h (Ideal.subset_span ⟨j,i,Ne.symm hij,rfl⟩)
  change (F.conjugation.coordinate.point k).ofConv (C.compactCoordinateMatrix i j) = 0
  rw [C.coordinate_star_apply,he,map_zero]

private theorem inverse_kernel {R S : Type} [CommRing R] [HopfAlgebra ℂ R]
    [CommRing S] [HopfAlgebra ℂ S] (f : R →ₐc[ℂ] S) (k : WithConv (S →ₐ[ℂ] ℂ)) :
    RingHom.ker f.toAlgHom.toRingHom ≤ RingHom.ker ((pointPullback f k)⁻¹).ofConv.toRingHom := by
  rw [← (pointPullback f).map_inv k]
  intro x hx
  change (k⁻¹).ofConv (f x) = 0
  change f x = 0 at hx
  rw [hx,map_zero]

namespace BlockInductionCoordinates
theorem restrict_stable (x : ℂ ⊗[ℝ] A) (hx : Q.restriction x = 0) :
    Q.restriction (F.conjugation.coordinate.equiv x) = 0 := by
  apply stable_kernel F.conjugation.coordinate Q.restriction
    Q.ambientPairPresentation.separates _ x hx
  intro k
  have hk := inverse_kernel Q.restriction k
  rw [Q.restriction_kernel] at hk ⊢
  exact C.block_kernel d hk

def realLevi : CoordinateConjugation B :=
  F.conjugation.coordinate.quotient Q.restriction Q.restriction_surjective Q.restrict_stable

theorem realLevi_apply (x) : Q.realLevi.equiv (Q.restriction x) =
    Q.restriction (F.conjugation.coordinate.equiv x) :=
  F.conjugation.coordinate.quotient_apply Q.restriction Q.restriction_surjective
    Q.restrict_stable x

theorem restrict_cartan_stable (x : B) (hx : Q.cartanRestriction x = 0) :
    Q.cartanRestriction (Q.realLevi.equiv x) = 0 := by
  obtain ⟨x,rfl⟩ := Q.restriction_surjective x
  rw [Q.realLevi_apply]
  let r := Q.cartanRestriction.comp Q.restriction
  refine stable_kernel F.conjugation.coordinate r Q.splitLeviPairPresentation.separates ?_ x hx
  intro k
  have hk := inverse_kernel r k
  have hker : RingHom.ker r.toAlgHom.toRingHom = C.splitCompactIdeal d Q.splitBasis :=
    Q.cartanRestriction_kernel
  rw [hker] at hk ⊢
  refine sup_le (C.block_kernel d (le_trans le_sup_left hk)) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,j,hij,rfl⟩
  have he : ((pointPullback r k)⁻¹).ofConv (C.splitCompactMatrix Q.splitBasis j i) = 0 :=
    hk (Ideal.mem_sup_right (Ideal.subset_span ⟨j,i,Ne.symm hij,rfl⟩))
  change (F.conjugation.coordinate.point (pointPullback r k)).ofConv
    (C.splitCompactMatrix Q.splitBasis i j) = 0
  rw [split_coordinate_star_apply Q,he,map_zero]

def realCartan : CoordinateConjugation D :=
  Q.realLevi.quotient Q.cartanRestriction Q.cartanRestriction_surjective Q.restrict_cartan_stable

theorem realCartan_apply (x) : Q.realCartan.equiv (Q.cartanRestriction x) =
    Q.cartanRestriction (Q.realLevi.equiv x) :=
  Q.realLevi.quotient_apply Q.cartanRestriction Q.cartanRestriction_surjective
    Q.restrict_cartan_stable x

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
