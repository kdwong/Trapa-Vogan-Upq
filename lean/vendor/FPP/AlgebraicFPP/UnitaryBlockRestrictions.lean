import AlgebraicFPP.UnitarySplitQuotientExistence
import AlgebraicFPP.UnitaryCompactIdealsReal
import AlgebraicFPP.SphericalStabilizerIntegral

/-! The compact Levi and maximally split Cartan in prescribed matrix coordinates. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open ABPTV

/-- The two successive compact restrictions, including the defining
ideals and linear reductivity of both compact subgroups. -/
structure BlockRestrictions (d : UnitaryBlockDatum p q)
    (s : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ)
    (B D : Type) [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D] where
  restriction : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B
  restriction_surjective : Function.Surjective restriction
  restriction_kernel : RingHom.ker restriction.toAlgHom.toRingHom = C.blockCompactIdeal d
  cartanRestriction : B →ₐc[ℂ] D
  cartanRestriction_surjective : Function.Surjective cartanRestriction
  cartanRestriction_kernel :
    RingHom.ker (cartanRestriction.comp restriction).toAlgHom.toRingHom =
      C.splitCompactIdeal d s
  block_points : AlgebraicPointsSeparate B
  block_reductive : IsLinearlyReductive.{0} B
  split_points : AlgebraicPointsSeparate D
  split_reductive : IsLinearlyReductive.{0} D

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

theorem exists_block_restrictions (K : CompactRealization A)
    (hF : F.conjugation.coordinate = CoordinateConjugation.complexification A)
    (d : UnitaryBlockDatum p q) (s : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ)
    (hs : (s : M)ᴴ * (s : M) = 1) :
    ∃ (B D : Type) (hB : CommRing B) (hD : CommRing D)
      (hBH : @HopfAlgebra ℂ B _ hB.toSemiring) (hDH : @HopfAlgebra ℂ D _ hD.toSemiring),
      letI := hB
      letI := hD
      letI := hBH
      letI := hDH
      Nonempty (C.BlockRestrictions d s B D) := by
  obtain ⟨B,hB,hBH,r,hr,hk⟩ := C.exists_block_quotient d
  letI := hB
  letI := hBH
  have hp := CompactRealization.quotient_points r hr
  obtain ⟨D,hD,hDH,t,ht,he⟩ := C.exists_split_quotient r s hr hk hp
  letI := hD
  letI := hDH
  have hu : Function.Surjective (t.comp r) := ht.comp hr
  have hp' := CompactRealization.quotient_points (t.comp r) hu
  refine ⟨B,D,hB,hD,hBH,hDH,⟨⟨r,hr,hk,t,ht,he,hp,?_,hp',?_⟩⟩⟩
  · have h := C.block_quotient_stable r hp hk
    rw [hF] at h
    let γ := CoordinateConjugation.complexification A
    exact K.subgroup_reductive hp (γ.quotient r hr h) r hr (γ.quotient_apply r hr h)
  have h := C.split_quotient_stable (t.comp r) hp' s hs he
  rw [hF] at h
  let γ := CoordinateConjugation.complexification A
  exact K.subgroup_reductive hp' (γ.quotient (t.comp r) hu h)
    (t.comp r) hu (γ.quotient_apply (t.comp r) hu h)

end UnitaryMatrixCoordinates

end ClassicalFPP
