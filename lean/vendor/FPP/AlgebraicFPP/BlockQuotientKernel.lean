import AlgebraicFPP.BlockMatrixQuotient

/-! Kernels for a second restriction to diagonal matrices. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule Matrix WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace RationalComodule
variable {B I : Type} [CommRing B] [HopfAlgebra ℂ B] [Fintype I] [DecidableEq I]

theorem diagonal_restriction_kernel {D E : Type} [CommRing D] [HopfAlgebra ℂ D]
    [CommRing E] [HopfAlgebra ℂ E] (r : B →ₐc[ℂ] D) (s : D →ₐc[ℂ] E)
    (hr : Function.Surjective r) (U : Matrix I I B)
    (hs : RingHom.ker s.toAlgHom.toRingHom =
      Ideal.span {x | ∃ i j, i ≠ j ∧ x = r (U i j)}) :
    RingHom.ker (s.comp r).toAlgHom.toRingHom =
      RingHom.ker r.toAlgHom.toRingHom ⊔ Ideal.span {x | ∃ i j, i ≠ j ∧ x = U i j} := by
  let f := r.toAlgHom.toRingHom
  let J := Ideal.span {x | ∃ i j, i ≠ j ∧ x = U i j}
  have he : RingHom.ker s.toAlgHom.toRingHom = J.map f := by
    unfold J
    rw [hs,Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨i,j,hij,rfl⟩
      exact ⟨U i j,⟨i,j,hij,rfl⟩,rfl⟩
    rintro ⟨y,⟨i,j,hij,rfl⟩,rfl⟩
    exact ⟨i,j,hij,rfl⟩
  change (RingHom.ker s.toAlgHom.toRingHom).comap f = RingHom.ker f ⊔ J
  rw [he,Ideal.comap_map_of_surjective' f hr,sup_comm]

end RationalComodule

end ClassicalFPP
