import Upq.Aq.LeviAlternation

/-! # Generation by regular Weyl numerators -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α : Type} [Fintype α] [DecidableEq α] (c : α → ℤ) {r : α → ℤ}

private theorem sign_twice (σ : Perm α) (F : RingOf α) :
    (σ.sign:ℤ) • (σ.sign:ℤ) • F = F := by
  rw [← mul_smul,← Units.val_mul,Int.units_mul_self,Units.val_one,one_smul]

private theorem numerator_mem (hr : chamber c r r) (S : AddSubgroup (RingOf α))
    (hs : ∀ x, chamber c r x → numerator c x ∈ S) (x : α → ℤ) :
    numerator c x ∈ S := by
  by_cases hn : Function.Injective (fun i ↦ (c i,x i))
  · obtain ⟨π,hp,hx⟩ := regular_order (fun i ↦ (c i,x i)) (Fintype.equivFin α) r hr
      (EulerOperation.enum_regular.mpr hn)
    have h := hs (x ∘ π) hx
    rw [numerator_move c x π hp] at h
    simpa only [sign_twice] using S.zsmul_mem h (π.sign:ℤ)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,h,hij⟩ := hn
  rw [singular_numerator c x hij (congrArg Prod.fst h) (congrArg Prod.snd h)]
  exact S.zero_mem

/-- A positive multiple of an alternating character belongs to every
additive subgroup containing the regular Weyl numerators. -/
theorem regular_span (hr : chamber c r r) (S : AddSubgroup (RingOf α))
    (hs : ∀ x, chamber c r x → numerator c x ∈ S) (F : RingOf α)
    (hF : ∀ σ : Perm α, (∀ i, c (σ i) = c i) → rename σ F = (σ.sign:ℤ) • F) :
    ∃ n : ℕ, 0 < n ∧ n • F ∈ S := by
  let W := univ.filter fun σ : Perm α ↦ ∀ i, c (σ i) = c i
  have alt (X : RingOf α) : ∑ σ ∈ W, (σ.sign:ℤ) • rename σ X ∈ S := by
    induction X using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k =>
      simp only [map_add,smul_add,sum_add_distrib]
      exact S.add_mem h k
    | single x n =>
      have h : ∑ σ ∈ W, (σ.sign:ℤ) • rename σ (AddMonoidAlgebra.single x n) =
          n • numerator c x := by
        rw [numerator,Finset.smul_sum]
        simp only [W,sum_filter]
        apply sum_congr rfl
        intro σ _
        split
        · rw [rename_single,AddMonoidAlgebra.smul_single,AddMonoidAlgebra.smul_single,
            smul_eq_mul,smul_eq_mul,mul_comm]
        rw [smul_zero]
      rw [h]
      exact S.zsmul_mem (numerator_mem c hr S hs x) n
  refine ⟨W.card,card_pos.mpr ⟨1,by simp [W]⟩,?_⟩
  have he : ∑ σ ∈ W, (σ.sign:ℤ) • rename σ F = W.card • F := by
    rw [← sum_const]
    exact sum_congr rfl fun σ h ↦ by rw [hF σ (mem_filter.mp h).2,sign_twice]
  rw [← he]
  exact alt F

end Upq.Aq.Pf.WeylTensor
end
