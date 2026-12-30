import AlgebraicFPP.Symplectic.UnitaryRealRestrictions
import Batteries.Tactic.OpenPrivate

/-! Stability of the two defining ideals under the compact real structure. -/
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

open private ClassicalFPP.UnitaryMatrixCoordinates.stable_kernel
    ClassicalFPP.UnitaryMatrixCoordinates.inverse_kernel
    ClassicalFPP.UnitaryMatrixCoordinates.block_kernel
  from AlgebraicFPP.Symplectic.UnitaryRealRestrictions

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)

theorem block_quotient_stable (hB : AlgebraicPointsSeparate B)
    (hk : RingHom.ker r.toAlgHom.toRingHom = C.blockCompactIdeal d)
    (x) (hx : r x = 0) : r (F.conjugation.coordinate.equiv x) = 0 := by
  apply ClassicalFPP.UnitaryMatrixCoordinates.stable_kernel
    F.conjugation.coordinate r hB _ x hx
  intro k
  have h := ClassicalFPP.UnitaryMatrixCoordinates.inverse_kernel r k
  rw [hk] at h ⊢
  exact ClassicalFPP.UnitaryMatrixCoordinates.block_kernel C d h

theorem split_quotient_stable (hB : AlgebraicPointsSeparate B)
    (s : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ) (hs : (s : M)ᴴ * (s : M) = 1)
    (hk : RingHom.ker r.toAlgHom.toRingHom = C.splitCompactIdeal d s)
    (x) (hx : r x = 0) : r (F.conjugation.coordinate.equiv x) = 0 := by
  apply ClassicalFPP.UnitaryMatrixCoordinates.stable_kernel
    F.conjugation.coordinate r hB _ x hx
  intro k
  have h := ClassicalFPP.UnitaryMatrixCoordinates.inverse_kernel r k
  rw [hk] at h ⊢
  refine sup_le (ClassicalFPP.UnitaryMatrixCoordinates.block_kernel C d
    (le_trans le_sup_left h)) (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,j,hij,rfl⟩
  let y := pointPullback r k
  have he : (y⁻¹).ofConv (C.splitCompactMatrix s j i) = 0 :=
    h (Ideal.mem_sup_right (Ideal.subset_span ⟨j,i,hij.symm,rfl⟩))
  have hstar : (C.splitCompactMatrix s).map (F.conjugation.coordinate.point y).ofConv =
      ((C.splitCompactMatrix s).map (y⁻¹).ofConv)ᴴ := by
    rw [unitarySplitCompactMatrix_eval,unitarySplitCompactMatrix_eval,
      Matrix.inv_eq_left_inv hs,C.coordinate_star,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  change (C.splitCompactMatrix s).map (F.conjugation.coordinate.point y).ofConv i j = 0
  rw [hstar,Matrix.conjTranspose_apply,Matrix.map_apply,he,star_zero]

end UnitaryMatrixCoordinates

end ClassicalFPP
