import ClassicalFPP.SectionTenIntegral
import ClassicalFPP.CoordinateConjugation
import SharedGK.RationalRepresentations.Points

/-! The Haar form on the regular functions and the adjoints of translations. -/
noncomputable section
open WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionTen
open RationalComodule ABPTV
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
  (γ : CoordinateConjugation A) (δ : CoordinateConjugation B)
  (r : A →ₐc[ℂ] B) (hr : ∀ x, δ.equiv (r x) = r (γ.equiv x))
  (y : Module.Dual ℂ A) (hy : ∀ p : Points A, ∀ x, y (leftTranslate p x) = y x)

local notation "θ" => pointPullback r (F := ℂ)


include hA in
theorem translate_one (x : A) : leftTranslate 1 x = x := by
  apply hA
  intro p
  exact (leftTranslate_eval 1 (toConv p) x).trans (by rw [one_mul])

include hA in
theorem translate_twice (p q : Points A) (x : A) :
    leftTranslate p (leftTranslate q x) = leftTranslate (q * p) x := by
  apply hA
  intro l
  change (toConv l).ofConv _ = (toConv l).ofConv _
  rw [leftTranslate_eval,leftTranslate_eval,leftTranslate_eval,mul_assoc]

include hA in
theorem translate_product (p : Points A) (x z : A) :
    leftTranslate p (x * z) = leftTranslate p x * leftTranslate p z := by
  apply hA
  intro l
  change (toConv l).ofConv _ = (toConv l).ofConv _
  rw [leftTranslate_eval,map_mul,map_mul,leftTranslate_eval,leftTranslate_eval]

include hB in
theorem restriction_translate (p : Points B) (x : A) :
    r (leftTranslate ((θ) p) x) = leftTranslate p (r x) := by
  apply hB
  intro k
  change ((θ) (toConv k)).ofConv _ = (toConv k).ofConv _
  rw [leftTranslate_eval,leftTranslate_eval,← map_mul]
  rfl

include hr in
theorem conjugate_restriction (p : Points B) : γ.point ((θ) p) = (θ) (δ.point p) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  change conj (p.ofConv (r (γ.equiv x))) = conj (p.ofConv (δ.equiv (r x)))
  rw [hr]

include hA in
theorem conjugate_translate (p : Points A) (x : A) :
    γ.equiv (leftTranslate p x) = leftTranslate (γ.point p) (γ.equiv x) := by
  apply hA
  intro k
  have ht (l : Points A) (a : A) : l.ofConv (γ.equiv a) = conj ((γ.point l).ofConv a) := by
    rw [CoordinateConjugation.point_apply,Complex.conj_conj]
  change (toConv k).ofConv _ = (toConv k).ofConv _
  rw [ht,leftTranslate_eval,leftTranslate_eval,ht,CoordinateConjugation.point_mul,
    γ.point_involutive p]

/-- Pairing of regular functions by an invariant integral and complex conjugation. -/
def regularForm : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ where
  toFun x := y.comp (LinearMap.mul ℂ A (γ.equiv x))
  map_add' x z := by
    ext a
    change y (γ.equiv (x + z) * a) = y (γ.equiv x * a) + y (γ.equiv z * a)
    rw [map_add,add_mul,map_add]
  map_smul' c x := by
    ext a
    change y (γ.equiv (c • x) * a) = conj c • y (γ.equiv x * a)
    rw [γ.equiv.map_smulₛₗ,smul_mul_assoc,map_smul]

include hA hy in
/-- The adjoint of translation by a point is translation by its
inverse conjugate. This identity holds at every complex point. -/
theorem regular_adjoint (p : Points A) (v w : A) :
    regularForm γ y (leftTranslate (γ.point p⁻¹) v) w =
      regularForm γ y v (leftTranslate p w) := by
  change y (γ.equiv (leftTranslate (γ.point p⁻¹) v) * w) = y (γ.equiv v * leftTranslate p w)
  rw [conjugate_translate hA,γ.point_involutive,← hy p,translate_product hA,
    translate_twice hA,inv_mul_cancel,translate_one hA]

include hA hy hr in
theorem restricted_adjoint (p : Points B) (v w : A) :
    regularForm γ y (leftTranslate ((θ) (δ.point p⁻¹)) v) w =
      regularForm γ y v (leftTranslate ((θ) p) w) := by
  rw [← conjugate_restriction γ δ r hr, map_inv]
  exact regular_adjoint hA γ y hy ((θ) p) v w

end ClassicalFPP.SectionTen
