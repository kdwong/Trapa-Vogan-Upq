import Upq.OscillatorDiagonal

/-! # Matrix coefficients on the tensor product with a conjugate space -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}

namespace Coefficients
variable {U : Type} [AddCommGroup U] [Module ℂ U] (H : Sesqui V) (K : Sesqui U)
local notation "e" => ConjugateSpace.of V
local notation "T" => ConjugateSpace V ⊗[ℂ] U

def conjugate (x : ConjugateSpace V) : ConjugateSpace V →ₗ[ℂ] ℂ where
  toFun y := conj (H ((e).symm x) ((e).symm y))
  map_add' := by intros; simp
  map_smul' := by intros; simp [map_smulₛₗ]

def element (x : ConjugateSpace V) (u : U) : T →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((conjugate H x).smulRight (K u))

theorem apply_element (x y : ConjugateSpace V) (u v : U) :
    element H K x u (y ⊗ₜ[ℂ] v) = conj (H ((e).symm x) ((e).symm y)) * K u v := rfl

def maps (x : ConjugateSpace V) : U →ₗ⋆[ℂ] T →ₗ[ℂ] ℂ where
  toFun u := element H K x u
  map_add' := by
    intro u v
    apply TensorProduct.ext'
    intro y w
    simp [apply_element,mul_add]
  map_smul' := by
    intro c u
    apply TensorProduct.ext'
    intro y w
    simp [apply_element,mul_left_comm]

def tensor : Sesqui T :=
  TensorProduct.lift (show ConjugateSpace V →ₗ⋆[ℂ] U →ₗ⋆[ℂ] T →ₗ[ℂ] ℂ from
    { toFun := maps H K
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        apply TensorProduct.ext'
        intro z w
        simp [maps,apply_element,add_mul]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro u
        apply TensorProduct.ext'
        intro z w
        simp [maps,apply_element,map_smulₛₗ,mul_assoc] })

theorem tensor_apply (x y : V) (u v : U) :
    tensor H K (e x ⊗ₜ[ℂ] u) (e y ⊗ₜ[ℂ] v) = K u v * conj (H x y) := by
  change element H K (e x) u (e y ⊗ₜ[ℂ] v) = _
  rw [apply_element,(e).symm_apply_apply,(e).symm_apply_apply,mul_comm]

end Coefficients
end Upq.Oscillator
end
