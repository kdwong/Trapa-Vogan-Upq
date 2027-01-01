import Upq.Aq.FactorOperators
import Upq.EnvelopingDensity

/-! # Simplicity of the external tensor product under the Levi matrix units -/

noncomputable section
open ClassicalFPP Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks.Factors
open Representations CompactProduct
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {F : Factors P} {Y : F.Modules}

private theorem stable (S : Submodule ℂ (F.Tensor Y))
    (hS : ∀ a v, v ∈ S → F.tensorUnits Y a v ∈ S)
    (i : Fin I.length) (a : UniversalEnvelopingAlgebra ℂ (F.K i).g) :
    ∀ x ∈ S, piTensorFactorAlgHom (V := fun j ↦ (Y j).V) i
      (lift ℂ (Y i).action a) x ∈ S := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X =>
    intro x hx
    rw [lift_ι_apply,(F.K i).coords.generator_expansion X]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    exact S.sum_mem fun a _ ↦ S.sum_mem fun b _ ↦ S.smul_mem _ (hS ⟨i,a,b⟩ x hx)
  | algebraMap c =>
    intro x hx
    simpa only [AlgHom.commutes,Module.algebraMap_end_apply] using S.smul_mem c hx
  | add a b ha hb =>
    intro x hx
    rw [map_add,map_add,LinearMap.add_apply]
    exact S.add_mem (ha x hx) (hb x hx)
  | mul a b ha hb =>
    intro x hx
    rw [map_mul,map_mul,Module.End.mul_apply]
    exact ha _ (hb x hx)

theorem tensor_simple (hc : ∀ i, (Y i).IsHarishChandra) (hi : ∀ i, (Y i).IsIrreducible) :
    Operators.FiniteLength (F.tensorUnits Y) := by
  let A (i) := UniversalEnvelopingAlgebra ℂ (F.K i).g
  let V (i) : Type := (Y i).V
  let _ : ∀ i, Module (A i) (V i) := fun i ↦ (Y i).envelopingModule
  let _ : ∀ i, IsScalarTower ℂ (A i) (V i) := fun i ↦ (Y i).envelopingScalarTower
  have h : ∀ i, IsSimpleModule (A i) (V i) := by
    intro i
    let := finiteTangent (F.K i).pair
    exact (Y i).enveloping_isSimpleModule_of_connected (F.K i).algebraic.separates
      (connectedPair (F.K i)) (hi i)
  apply Operators.of_simple
  intro S hS
  refine eq_bot_or_eq_top_of_piTensorProduct_invariant (A := A) (V := V) ?_ S (stable S hS)
  intro i
  let := finiteTangent (F.K i).pair
  have := (hi i).1
  obtain ⟨τ,hτ⟩ := exists_occurring_compactType (Y i).coaction
  exact (Y i).envelopingEnd_scalar_of_finite_multiplicity τ.action (F.K i).algebraic.separates
    (connectedPair (F.K i)) (hi i) ((Y i).finite_compactHom (hc i) _ τ.action) hτ

end Upq.Aq.Blocks.Factors
end
