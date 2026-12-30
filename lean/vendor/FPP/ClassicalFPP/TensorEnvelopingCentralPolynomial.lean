import ClassicalFPP.EnvelopingCharacterTranslation
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.TensorProduct.Maps

set_option maxHeartbeats 550000

noncomputable section

open UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g F V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "E" => Module.End ℂ F
local notation "A" => E ⊗[ℂ] U
local notation "left" => (Algebra.TensorProduct.includeLeft : E →ₐ[ℂ] A)
local notation "right" => (Algebra.TensorProduct.includeRight : U →ₐ[ℂ] A)

variable (d : g →ₗ⁅ℂ⁆ E)

private theorem tensorLeft_commute_tensorRight (a : E) (b : U) :
    Commute (left a) (right b) :=
  (Commute.one_right a).tmul (Commute.one_left b)

private def tensorUniversalLieAction (d : g →ₗ⁅ℂ⁆ E) : g →ₗ⁅ℂ⁆ A := by
  let L := (left).toLieHom.comp d
  let R := (right).toLieHom.comp (ι ℂ)
  refine { toLinearMap := L.toLinearMap + R.toLinearMap, map_lie' := ?_ }
  intro x y
  have h1 (x y : g) : ⁅L x, R y⁆ = 0 :=
    sub_eq_zero.mpr (tensorLeft_commute_tensorRight (d x) (ι ℂ y))
  have h2 (x y : g) : ⁅R x, L y⁆ = 0 :=
    sub_eq_zero.mpr (tensorLeft_commute_tensorRight (d y) (ι ℂ x)).symm
  change L ⁅x, y⁆ + R ⁅x, y⁆ = ⁅L x + R x, L y + R y⁆
  rw [L.map_lie, R.map_lie, add_lie, lie_add, lie_add, h1, h2, add_zero, zero_add]

/-- The diagonal enveloping action with the second factor left universal. -/
def tensorUniversalEnvelopingAction (d : g →ₗ⁅ℂ⁆ E) : U →ₐ[ℂ] A :=
  lift ℂ (tensorUniversalLieAction d)

@[simp] theorem tensorUniversalEnvelopingAction_ι (d : g →ₗ⁅ℂ⁆ E) (x : g) :
    tensorUniversalEnvelopingAction d (ι ℂ x) = left (d x) + right (ι ℂ x) := by
  unfold tensorUniversalEnvelopingAction
  rw [lift_ι_apply]
  rfl

variable (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The diagonal Lie action on a tensor product of two Lie algebra modules. -/
def diagonalTensorLieAction (d : g →ₗ⁅ℂ⁆ E) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) : g →ₗ⁅ℂ⁆ Module.End ℂ (F ⊗[ℂ] V) :=
  letI := LieRingModule.compLieHom F d
  letI := LieModule.compLieHom F d
  letI := LieRingModule.compLieHom V σ
  letI := LieModule.compLieHom V σ
  LieModule.toEnd ℂ g (F ⊗[ℂ] V)

theorem diagonalTensorLieAction_tmul (d : g →ₗ⁅ℂ⁆ E)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (x : g) (v : F) (w : V) :
    diagonalTensorLieAction d σ x (v ⊗ₜ[ℂ] w) =
      d x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] σ x w := by
  let _ := LieRingModule.compLieHom F d
  let _ := LieModule.compLieHom F d
  let _ := LieRingModule.compLieHom V σ
  let _ := LieModule.compLieHom V σ
  exact TensorProduct.LieModule.lie_tmul_right x v w

/-- Specialization of the universal action at the second Lie algebra module. -/
def tensorEnvelopingSpecialization (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) : A →ₐ[ℂ] Module.End ℂ (F ⊗[ℂ] V) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ E) (lift ℂ σ))

@[simp] theorem tensorEnvelopingSpecialization_tmul (a : E) (b : U) (v : F) (w : V) :
    tensorEnvelopingSpecialization σ (a ⊗ₜ[ℂ] b) (v ⊗ₜ[ℂ] w) = a v ⊗ₜ[ℂ] lift ℂ σ b w := by
  simp only [tensorEnvelopingSpecialization, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, AlgHom.id_apply]

theorem tensorEnvelopingSpecialization_comp_universal (d : g →ₗ⁅ℂ⁆ E)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (tensorEnvelopingSpecialization σ).comp (tensorUniversalEnvelopingAction d) =
      lift ℂ (diagonalTensorLieAction d σ) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change tensorEnvelopingSpecialization σ (tensorUniversalEnvelopingAction d (ι ℂ x)) =
    lift ℂ (diagonalTensorLieAction d σ) (ι ℂ x)
  rw [tensorUniversalEnvelopingAction_ι, map_add, lift_ι_apply]
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.add_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, tensorEnvelopingSpecialization_tmul, map_one,
    Module.End.one_apply, lift_ι_apply, diagonalTensorLieAction_tmul]

local notation "Z" => Subalgebra.center ℂ U

/-- Evaluate a central polynomial at the universal diagonal action of a central
element, with its coefficients acting on the second factor. -/
def universalTensorCentralPolynomial (d : g →ₗ⁅ℂ⁆ E) (z : Z) (q : Polynomial Z) : A :=
  q.eval₂ ((right).comp (Z).val).toRingHom (tensorUniversalEnvelopingAction d z.val)

private theorem tensorEnvelopingSpecialization_comp_center
    (χ : Z →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter σ χ) :
    (tensorEnvelopingSpecialization σ).comp ((right).comp (Z).val) =
      (Algebra.ofId ℂ (Module.End ℂ (F ⊗[ℂ] V))).comp χ := by
  apply AlgHom.ext
  intro z
  apply TensorProduct.ext'
  intro v w
  change tensorEnvelopingSpecialization σ (right z.val) (v ⊗ₜ[ℂ] w) =
    (algebraMap ℂ (Module.End ℂ (F ⊗[ℂ] V)) (χ z)) (v ⊗ₜ[ℂ] w)
  rw [Algebra.TensorProduct.includeRight_apply, tensorEnvelopingSpecialization_tmul,
    Module.End.one_apply, hχ z w, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    Module.End.one_apply, TensorProduct.tmul_smul]

/-- At a module of infinitesimal character `χ`, the universal polynomial
specializes by applying `χ` to its coefficients. -/
theorem tensorEnvelopingSpecialization_universalTensorCentralPolynomial
    (d : g →ₗ⁅ℂ⁆ E) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Z →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter σ χ)
    (z : Z) (q : Polynomial Z) :
    tensorEnvelopingSpecialization σ (universalTensorCentralPolynomial d z q) =
      Polynomial.aeval (lift ℂ (diagonalTensorLieAction d σ) z.val) (q.map χ.toRingHom) := by
  change (tensorEnvelopingSpecialization σ).toRingHom
    (q.eval₂ ((right).comp (Z).val).toRingHom (tensorUniversalEnvelopingAction d z.val)) = _
  rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hA := congrArg AlgHom.toRingHom (tensorEnvelopingSpecialization_comp_center (F := F) σ χ hχ)
  have hz := DFunLike.congr_fun (tensorEnvelopingSpecialization_comp_universal d σ) z.val
  exact congrArg₂ (fun f a ↦ q.eval₂ f a) hA hz

end ClassicalFPP
