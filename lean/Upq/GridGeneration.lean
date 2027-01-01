import Upq.GridShifts

/-! # Generation of a compact highest weight space by its least degree -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

variable {w : Index p q → ℝ} {d : ℝ} {M : Submodule ℂ (Poly p q r s)}
  (hv : Invariant p q r s (upperRows r s w))

include hv

theorem mixed_preserves :
    ∀ f ∈ layer p q r s d ⊓ upperRows r s w,
      mixedCasimir p q r s f ∈ layer p q r s d ⊓ upperRows r s w := by
  intro f hf
  rw [mixedCasimir,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b _ ↦ ?_
  split
  · rename_i hab
    have hu := (cross_upper hv hf.1 hf.2 (Ne.symm hab)).2
    have hl := contract_layer hf.1 a b
    exact ⟨by simpa using create_layer hl a b,(cross_upper hv hl hu hab).1⟩
  · exact zero_mem _

theorem mixed_range (h : d ≠ ∑ i, |w i|) {f}
    (hf : f ∈ layer p q r s d ⊓ upperRows r s w) :
    ∃ k ∈ layer p q r s d ⊓ upperRows r s w, mixedCasimir p q r s k = f := by
  let V := layer p q r s d ⊓ upperRows r s w
  let _ := layer_finite p q r s d
  let _ : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (S₂ := layer p q r s d) inf_le_left
  let T : V →ₗ[ℂ] V := (mixedCasimir p q r s).restrict (mixed_preserves hv)
  have hi : Function.Injective T := fun x y he ↦
    Subtype.ext (mixed_injective h x.property y.property (congrArg Subtype.val he))
  obtain ⟨k,hk⟩ := LinearMap.surjective_of_injective hi ⟨f,hf⟩
  exact ⟨k,k.property,congrArg Subtype.val hk⟩

theorem generate_layer (hM : Invariant p q r s M)
    (h₀ : layer p q r s (∑ i, |w i|) ⊓ upperRows r s w ≤ M)
    (n : ℕ) (hd : d < n) : layer p q r s d ⊓ upperRows r s w ≤ M := by
  induction n generalizing d with
  | zero =>
    intro f hf
    by_cases h : f = 0
    · rw [h]; exact zero_mem _
    obtain ⟨m,hm⟩ := support_nonempty.mpr h
    rw [← (mem_layer _ _).mp hf.1 m hm,Nat.cast_zero] at hd
    exact False.elim ((Nat.cast_nonneg _).not_gt hd)
  | succ n ih =>
    by_cases h : d = ∑ i, |w i|
    · exact h.symm ▸ h₀
    intro f hf
    obtain ⟨k,hk,rfl⟩ := mixed_range hv h hf
    rw [mixedCasimir,LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    split
    · rename_i hab
      have hu := (cross_upper hv hk.1 hk.2 (Ne.symm hab)).2
      have hl := contract_layer hk.1 a b
      have ht := (cross_upper hv hl hu hab).2
      rw [Nat.cast_succ] at hd
      have h₁ := hM _ _ hab _ (ih (d := d-2) (by linarith) ⟨hl,hu⟩)
      have h₂ := ih (d := d-2-2) (by linarith) ⟨contract_layer hl b a,ht⟩
      rw [cross,LinearMap.sub_apply] at h₁
      simpa using M.add_mem h₁ h₂
    · exact zero_mem _

theorem generate (hM : Invariant p q r s M)
    (h₀ : layer p q r s (∑ i, |w i|) ⊓ upperRows r s w ≤ M) :
    upperRows r s w ≤ M := by
  intro f hf
  rw [← sum_homogeneousComponent f]
  exact M.sum_mem fun n _ ↦ generate_layer (d := (n:ℝ)) hv hM h₀ (n+1) (by exact_mod_cast Nat.lt_succ_self n)
    ⟨layer_component n f,upper_component hf n⟩

end Upq.Oscillator.Grid
end
