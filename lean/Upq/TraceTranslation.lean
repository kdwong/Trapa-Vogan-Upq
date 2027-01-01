import Upq.OscillatorStage
import ClassicalFPP.EnvelopingCharacterTranslation
import AlgebraicFPP.UnitaryInfinitesimalOrbit

/-! # Translation of a matrix infinitesimal character by an arbitrary determinant power -/

noncomputable section
open ClassicalFPP Submodule UniversalEnvelopingAlgebra
namespace Upq.Oscillator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "L" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ L

def traceChar (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := Matrix.traceLinearMap _ ℂ ℂ
  map_lie' {x y} := by
    change Matrix.trace ⁅x,y⁆ = ⁅Matrix.trace x, Matrix.trace y⁆
    rw [Ring.lie_def, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, mul_comm, sub_self, sub_self]

theorem traceChar_single (i j : Fin n) :
    traceChar n (Matrix.single i j 1) = if i = j then 1 else 0 := by
  change Matrix.trace (Matrix.single i j (1 : ℂ)) = _
  rw [Matrix.trace, Finset.sum_eq_single i]
  · simp [Matrix.single_apply, eq_comm]
  · intro k _ hk
    simp [hk.symm]
  · simp

private theorem translate_relations {η ν : Fin n → ℂ} (c : ℂ)
    (he : ∀ i, η i = ν i + c) {u : U} (hu : u ∈ matrixHighestWeightRelations η) :
    characterTranslation (traceChar n) c u ∈ matrixHighestWeightRelations ν := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro x (⟨i,j,hl,rfl⟩|⟨i,rfl⟩)
    · rw [characterTranslation_ι, traceChar_single, if_neg hl.ne, mul_zero, map_zero, add_zero]
      exact subset_span (Or.inl ⟨i,j,hl,rfl⟩)
    · rw [map_sub, characterTranslation_ι, traceChar_single, if_pos rfl, mul_one,
        AlgHom.commutes, he, map_add, add_sub_add_right_eq_sub]
      exact subset_span (Or.inr ⟨i,rfl⟩)
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ hy
    rw [smul_eq_mul, map_mul, ← smul_eq_mul]
    exact Submodule.smul_mem _ _ hy

/-- The same Verma-module definition as for a linear unitary group, applied
to a Lie algebra action which may integrate only on the double cover. -/
def Central (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (Λ : Fin n → ℝ) : Prop :=
  let η : Fin n → ℂ := fun i ↦ (Λ i : ℂ) - ((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2
  (1 : U) ∉ matrixHighestWeightRelations η ∧
    ∀ z : Subalgebra.center ℂ U, ∃ c : ℂ,
      z.val - algebraMap ℂ _ c ∈ matrixHighestWeightRelations η ∧
        ∀ v, lift ℂ σ z.val v = c • v

abbrev shifted (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (t : ℝ) :=
  characterTwistAt V σ (traceChar n) (t : ℂ)

theorem Central.shift {σ : L →ₗ⁅ℂ⁆ Module.End ℂ V} {Λ : Fin n → ℝ} (h : Central σ Λ)
    (t : ℝ) : Central (shifted σ t) (fun i ↦ Λ i + t) := by
  constructor
  · intro hu
    apply h.1
    simpa only [map_one] using
      translate_relations (ν := fun i ↦ (Λ i : ℂ) - ((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2)
        (t : ℂ) (fun i ↦ by push_cast; ring) hu
  intro z
  obtain ⟨c,hc,hz⟩ := h.2 (characterTranslationCenter (traceChar n) (t : ℂ) z)
  refine ⟨c,?_,?_⟩
  · have ht := translate_relations (ν := fun i ↦ ((Λ i + t : ℝ) : ℂ) -
        ((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2) (-(t : ℂ)) (fun i ↦ by push_cast; ring) hc
    rwa [map_sub, AlgHom.commutes, characterTranslationCenter_coe, ← AlgHom.comp_apply,
      characterTranslation_comp, neg_add_cancel, characterTranslation_zero, AlgHom.id_apply] at ht
  · rw [shifted, lift_characterTwistAt]
    exact hz

end Upq.Oscillator
end
