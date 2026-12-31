import Upq.TensorDifferentiation

/-! # Contraction of the indices of a permutation

A fixed point contributes a trace. Removing a position from a longer
cycle replaces the two incident matrices by their product. -/

noncomputable section
namespace Upq.Invariant
open Matrix Finset
open scoped Classical
variable {α β : Type} [Fintype α] [DecidableEq α]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cycles (σ : Equiv.Perm ι) (A : ι → Mat α) : ℂ :=
  ∑ x : ι → α, ∏ i, A i (x i) (x (σ i))

omit [DecidableEq α] in
private theorem option_sum (f : (Option ι → α) → ℂ) :
    ∑ x, f x = ∑ y : ι → α, ∑ a : α, f (fun i ↦ Option.casesOn i a y) := by
  rw [← (Equiv.piOptionEquivProd (α := ι) (β := fun _ ↦ α)).symm.sum_comp f,
    Fintype.sum_prod_type_right]
  rfl

omit [DecidableEq α] in
private theorem cycles_fixed (τ : Equiv.Perm ι) (A : Option ι → Mat α) :
    cycles (Equiv.optionCongr τ) A = trace (A none) * cycles τ (fun i ↦ A (some i)) := by
  rw [cycles,option_sum,cycles,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.prod_option,Equiv.optionCongr_apply,Option.map_none,Option.map_some,
    ← Finset.sum_mul]
  rfl


omit [DecidableEq α] in
private theorem cycles_remove (τ : Equiv.Perm ι) (j : ι) (A : Option ι → Mat α) :
    cycles (Equiv.swap none (some (τ j)) * Equiv.optionCongr τ) A =
    cycles τ (fun i ↦ if i = j then A (some i) * A none else A (some i)) := by
  rw [cycles,option_sum,cycles]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_prod_erase _ (fun i ↦ (if i = j then A (some i) * A none else A (some i))
    (x i) (x (τ i))) (mem_univ j),if_pos rfl,Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.prod_option, ← mul_prod_erase _ _ (mem_univ j)]
  simp only [Equiv.Perm.mul_apply,Equiv.optionCongr_apply,Option.map_none,Option.map_some,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [← mul_assoc,mul_comm (A none _ _)]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  have hn := (mem_erase.mp hi).1
  have ht : some (τ i) ≠ some (τ j) := fun h ↦ hn (τ.injective (Option.some.inj h))
  rw [if_neg hn, Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) ht]

omit [DecidableEq α] in
theorem cycles_mem (S : Submodule ℂ (β → ℂ)) (P : (β → Mat α) → Prop)
    (one : (fun _ ↦ (1 : ℂ)) ∈ S)
    (mul : ∀ A B, P A → P B → P (fun z ↦ A z * B z))
    (tr : ∀ A, P A → ∀ f ∈ S, (fun z ↦ trace (A z) * f z) ∈ S)
    (σ : Equiv.Perm ι) (A : ι → β → Mat α) (ha : ∀ i, P (A i)) :
    (fun z ↦ cycles σ (fun i ↦ A i z)) ∈ S := by
  classical
  revert σ A
  refine Fintype.induction_empty_option (P := fun J [_] ↦ ∀ [DecidableEq J]
    (σ : Equiv.Perm J) (A : J → β → Mat α), (∀ i, P (A i)) →
      (fun z ↦ cycles σ (fun i ↦ A i z)) ∈ S) ?_ ?_ ?_ ι
  · intro ι κ _ e ih _ σ A ha
    let := Fintype.ofEquiv κ e.symm
    let τ := (e.trans σ).trans e.symm
    have he (z) : cycles τ (fun i ↦ A (e i) z) = cycles σ (fun i ↦ A i z) := by
      apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl α))
      intro x
      refine Fintype.prod_equiv e _ _ (fun i ↦ ?_)
      simp [τ]
    simp_rw [← he]
    exact ih τ (fun i ↦ A (e i)) fun _ ↦ ha _
  · intro _ σ A _
    simpa [cycles] using one
  · intro ι _ ih d σ A ha
    let di := Classical.typeDecidableEq ι
    have de : d = (by clear ha A σ d; infer_instance : DecidableEq (Option ι)) := Subsingleton.elim _ _
    subst d
    obtain ⟨⟨b,τ⟩,rfl⟩ := Equiv.Perm.decomposeOption.symm.surjective σ
    rw [Equiv.Perm.decomposeOption_symm_apply]
    cases b with
    | none =>
      rw [Equiv.swap_self]
      change (fun z ↦ cycles (Equiv.optionCongr τ) (fun i ↦ A i z)) ∈ S
      simp_rw [cycles_fixed]
      exact tr _ (ha none) _ (ih τ (fun i ↦ A (some i)) fun _ ↦ ha _)
    | some b =>
      obtain ⟨j,rfl⟩ := τ.surjective b
      simp_rw [cycles_remove]
      apply ih τ (fun i z ↦ if i = j then A (some i) z * A none z else A (some i) z)
      intro i
      by_cases h : i = j
      · simp only [if_pos h]; exact mul _ _ (ha _) (ha _)
      simp only [if_neg h]
      exact ha _

theorem expand (S : Submodule ℂ (β → ℂ)) (P : (β → Mat α) → Prop)
    (one : (fun _ ↦ (1 : ℂ)) ∈ S)
    (mul : ∀ A B, P A → P B → P (fun z ↦ A z * B z))
    (tr : ∀ A, P A → ∀ f ∈ S, (fun z ↦ trace (A z) * f z) ∈ S)
    {D : Set (Mat α)} {L : β → ι → Mat α}
    (hp : ∀ i, ∀ B ∈ D, P (fun z ↦ L z i * B))
    {C : Mat (ι → α)} (hc : C ∈ actions ι D) : coefficient L C ∈ S := by
  induction hc using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨A,σ,ha,rfl⟩ := ha
    have h := cycles_mem S P one mul tr σ.symm _ (fun i ↦ hp i _ (ha i))
    convert h using 1
    funext z
    change trace (box A * shuffle α σ * box (L z)) = _
    rw [trace_mul_cycle,box_mul]
    simp only [Matrix.trace,diag_apply,mul_shuffle,box_apply,Function.comp_apply,cycles]
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ ih ik => rw [map_add]; exact S.add_mem ih ik
  | smul a _ _ ih => rw [map_smul]; exact S.smul_mem a ih

end Upq.Invariant
