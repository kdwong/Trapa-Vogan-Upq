import Upq.OrientedSwap

/-! # Ordering signed parameters including ties -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {u v : Weight n} {σ : Perm (Fin n)} {D : Rows}


def Endpoints (A : Order n) (u v : Weight n) : Prop :=
  ∀ i, (u i = (A.row i).u ∧ v i = (A.row i).v) ∨ (u i = (A.row i).v ∧ v i = (A.row i).u)

theorem Endpoints.sum (h : A.Endpoints u v) : u + v = A.γ := by
  funext i
  rw [Pi.add_apply,γ,Row.γ]
  rcases h i with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv]
  exact add_comm _ _

def priority (A : Order n) (u v : Weight n) (i : Fin n) : ℤ :=
  n * (u i - v i) - (A.σ.symm i).val

theorem priority_diff {i j : Fin n} (h : A.priority u v i ≤ A.priority u v j) :
    u i - v i ≤ u j - v j := by
  by_contra! hn
  have he := mul_le_mul_of_nonneg_left (show u j - v j + 1 ≤ u i - v i by omega)
    (show 0 ≤ (n:ℤ) by omega)
  rw [mul_add,mul_one] at he
  unfold priority at h
  have := (A.σ.symm i).isLt
  omega

theorem ordered_fixed (ha : A.Presents D)
    (hs : Antitone (A.priority A.upperEnd A.lowerEnd ∘ σ)) : σ = A.σ := by
  let τ := A.σ.symm * σ
  have ht : StrictMono τ := by
    intro i j hij
    by_contra! he
    have hv := ha.2.2 he
    simp only [Function.comp_apply,τ,Perm.mul_apply,apply_symm_apply,ν,Row.radius,
      Row.diameter] at hv
    have hd : (A.row (σ j)).u - (A.row (σ j)).v ≥
        (A.row (σ i)).u - (A.row (σ i)).v := by exact_mod_cast (by linarith :
          (((A.row (σ i)).u - (A.row (σ i)).v : ℤ) : ℝ) ≤
            (((A.row (σ j)).u - (A.row (σ j)).v : ℤ) : ℝ))
    have hl := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg n)
    have hk := hs hij.le
    simp only [Function.comp_apply,priority,upperEnd,lowerEnd] at hk
    have hh : τ j < τ i := lt_of_le_of_ne he (τ.injective.ne hij.ne.symm)
    simp only [τ,Perm.mul_apply] at hh
    omega
  have hr : StrictMono τ.symm := by
    intro i j h
    apply ht.lt_iff_lt.mp
    rwa [apply_symm_apply,apply_symm_apply]
  apply Equiv.ext
  intro i
  have he : i ≤ τ i := ht.le_apply
  have hh : τ i ≤ τ.symm (τ i) := hr.le_apply
  rw [symm_apply_apply] at hh
  have hf : A.σ.symm (σ i) = i := le_antisymm hh he
  apply A.σ.symm.injective
  rw [hf,symm_apply_apply]

end Upq.Angular.Order
