import Upq.FactorAction

/-! # Commutation on the missing highest weight -/

noncomputable section
open ClassicalFPP
namespace Upq
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def CommutesOn (M : Submodule ℂ V) (T R : Module.End ℂ V) : Prop :=
  ∀ x ∈ M, T (R x) = R (T x)

theorem CommutesOn.symm {M : Submodule ℂ V} {T R : Module.End ℂ V}
    (h : CommutesOn M T R) : CommutesOn M R T := fun x hx ↦ (h x hx).symm

theorem commutes_adjoin {M : Submodule ℂ V} {S : Set (Module.End ℂ V)}
    (hst : ∀ T ∈ Algebra.adjoin ℂ S, ∀ x ∈ M, T x ∈ M)
    {R : Module.End ℂ V} (hc : ∀ T ∈ S, CommutesOn M T R)
    {T : Module.End ℂ V} (h : T ∈ Algebra.adjoin ℂ S) : CommutesOn M T R := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact hc a ha
  | algebraMap c =>
    intro x _
    simp [Module.algebraMap_end_apply]
  | add a b _ _ ha hb =>
    intro x hx
    simp [ha x hx, hb x hx]
  | mul a b _ hB ha hb =>
    intro x hx
    simp only [Module.End.mul_apply, hb x hx, ha _ (hst b hB x hx)]

namespace TensorPair
open Upq.Compact
variable {p q : ℕ} {E : Action p q V} {δ : Dominant p q}

theorem commute_at_missing (hE : MatrixUnits E) (hδ : highest E δ = ⊥)
    {A B : Module.End ℂ (Space (Index p q) V)}
    (hA : A ∈ firstAlgebra E sign) (hB : B ∈ secondAlgebra E sign) :
    CommutesOn (highest (coupled E) δ) A B := by
  apply commutes_adjoin (S := {signLeft sign, left E})
    (fun _ h _ hx ↦ (first_intertwines hE h).map_highest hx) _ hA
  intro T hT
  apply CommutesOn.symm
  apply commutes_adjoin (S := {signRight sign, right E})
    (fun _ h _ hx ↦ (second_intertwines hE h).map_highest hx) _ hB
  intro R hR
  apply CommutesOn.symm
  have h₁ : left E ∈ firstAlgebra E sign := Algebra.subset_adjoin (by simp)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT hR
  rcases hT with rfl|rfl <;> rcases hR with rfl|rfl
  · exact commute_signs sign v
  · exact commute_signLeft E sign v
  · exact commute_signRight E sign v
  · exact commute_tensors E hE v (trace_zero hδ hv)
      (trace_zero hδ ((first_intertwines hE h₁).map_highest hv))

/-- The subspace spanned by A₁A₂v in (4). -/
def cyclic (E : Action p q V) (v : Space (Index p q) V) :=
  doubleOrbit (firstAlgebra E sign) (secondAlgebra E sign) v

theorem product_mem {v : Space (Index p q) V} {A B : Module.End ℂ (Space (Index p q) V)}
    (hA : A ∈ firstAlgebra E sign) (hB : B ∈ secondAlgebra E sign) :
    A (B v) ∈ cyclic E v := Submodule.subset_span ⟨(⟨A,hA⟩,⟨B,hB⟩),rfl⟩

theorem self_mem_cyclic (E : Action p q V) (v : Space (Index p q) V) :
    v ∈ cyclic E v := product_mem (v := v) (firstAlgebra E sign).one_mem (secondAlgebra E sign).one_mem

theorem cyclic_le {v : Space (Index p q) V} (hE : MatrixUnits E)
    (hv : v ∈ highest (coupled E) δ) : cyclic E v ≤ highest (coupled E) δ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨A,B⟩,rfl⟩
  exact (first_intertwines hE A.property).map_highest
    ((second_intertwines hE B.property).map_highest hv)

theorem first_preserves {v x : Space (Index p q) V} {T : Module.End ℂ (Space (Index p q) V)}
    (hT : T ∈ firstAlgebra E sign) (hx : x ∈ cyclic E v) : T x ∈ cyclic E v := by
  have h : cyclic E v ≤ (cyclic E v).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨A,B⟩,rfl⟩
    exact product_mem (v := v) ((firstAlgebra E sign).mul_mem hT A.property) B.property
  exact h hx

theorem second_preserves {v x : Space (Index p q) V} {T : Module.End ℂ (Space (Index p q) V)}
    (hE : MatrixUnits E) (hδ : highest E δ = ⊥) (hv : v ∈ highest (coupled E) δ)
    (hT : T ∈ secondAlgebra E sign) (hx : x ∈ cyclic E v) : T x ∈ cyclic E v := by
  have h : cyclic E v ≤ (cyclic E v).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨A,B⟩,rfl⟩
    change T (A.val (B.val v)) ∈ cyclic E v
    rw [← commute_at_missing hE hδ A.property hT _
      ((second_intertwines hE B.property).map_highest hv)]
    exact product_mem (v := v) A.property ((secondAlgebra E sign).mul_mem hT B.property)
  exact h hx

end TensorPair
end Upq
