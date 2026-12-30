import ClassicalFPP.RelativeCompactFiniteMultiplicity

/-! The maximal real grading in a tensor product. -/
noncomputable section
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

/-- The vector $v$ spans the part of real grade at least $t.re$.
In particular the remaining space is spanned by eigenvectors of
strictly lower real grade. The vector may be zero if the upper
bound is not attained. -/
def HighestGrade (T : Module.End ℂ V) (t : ℂ) (v : V) : Prop :=
  T v = t • v ∧ ∀ S : Submodule ℂ V, v ∈ S →
    (∀ z : ℂ, z.re < t.re → ∀ y, T y = z • y → y ∈ S) → ∀ y, y ∈ S

namespace HighestGrade
variable {A : Module.End ℂ E} {B : Module.End ℂ V} {r t : ℂ} {u : E} {v : V}

theorem tensor (hu : HighestGrade A r u) (hv : HighestGrade B t v)
    (T : Module.End ℂ (E ⊗[ℂ] V))
    (hT : ∀ x y, T (x ⊗ₜ[ℂ] y) = A x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] B y) :
    HighestGrade T (r+t) (u ⊗ₜ[ℂ] v) := by
  have ht {x : E} {y : V} {a b : ℂ} (hx : A x = a • x) (hy : B y = b • y) :
      T (x ⊗ₜ[ℂ] y) = (a+b) • (x ⊗ₜ[ℂ] y) := by
    rw [hT,hx,hy]
    simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]
  refine ⟨ht hu.1 hv.1,?_⟩
  intro S huv hs w
  have hv' (x : E) : x ⊗ₜ[ℂ] v ∈ S := by
    apply hu.2 (S.comap ((TensorProduct.mk ℂ E V).flip v)) huv _ x
    intro a ha z hz
    exact hs (a+t) (by simp only [Complex.add_re]; linarith)
      _ (ht hz hv.1)
  have h' (x : E) (y : V) : x ⊗ₜ[ℂ] y ∈ S := by
    apply hv.2 (S.comap (TensorProduct.mk ℂ E V x)) (hv' x) _ y
    intro b hb z hz
    apply hu.2 (S.comap ((TensorProduct.mk ℂ E V).flip z)) _ _ x
    · exact hs (r+b) (by simp only [Complex.add_re]; linarith) _ (ht hu.1 hz)
    intro a ha p hp
    exact hs (a+b) (by simp only [Complex.add_re]; linarith) _ (ht hp hz)
  induction w using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul x y => exact h' x y
  | add _ _ hi hj => exact S.add_mem hi hj

theorem compact_tensor {D : Type} [CommRing D] [HopfAlgebra ℂ D]
    [TauCeti.Comodule ℂ D E] [TauCeti.Comodule ℂ D V] {x : AlgebraicGroupLieAlgebra ℂ D}
    (hu : HighestGrade (RationalComodule.lieAction (B := D) E x) r u)
    (hv : HighestGrade (RationalComodule.lieAction (B := D) V x) t v) :
    letI := TauCeti.Comodule.tensor ℂ D E V
    HighestGrade (RationalComodule.lieAction (B := D) (E ⊗[ℂ] V) x) (r+t) (u ⊗ₜ[ℂ] v) := by
  letI := TauCeti.Comodule.tensor ℂ D E V
  apply hu.tensor hv
  intro a b
  change coactComponent (tangentFunctional D x) (a ⊗ₜ[ℂ] b) = _
  rw [differential_tensor x]
  rfl

end HighestGrade

end ClassicalFPP
