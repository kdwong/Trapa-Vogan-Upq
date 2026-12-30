import Upq.PositionForm
import Upq.Fusion

/-! # Signed transpositions on the fixed weight space -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}

namespace Space

theorem shuffle_swap (L : Space n) (σ : Perm (Fin d)) (k l : Fin d) (x : (L.power d).V) :
    L.shuffle σ (L.shuffle (swap k l) x) = L.shuffle (swap (σ k) (σ l)) (L.shuffle σ x) := by
  rw [shuffle_product,shuffle_product]
  have h : σ * swap k l = swap (σ k) (σ l) * σ := by
    apply Equiv.ext
    intro i
    exact (σ.injective.swap_apply k l i).symm
  rw [h]

def signedSwap (L : Space n) (γ : Weight n) (ε : ℝ) (i j : Fin d) :
    Module.End ℂ ((L.power d).weight γ) :=
  (ε:ℂ) • (L.shuffle (swap i j)).restrict (fun _ hx ↦ L.shuffle_weight _ hx)

variable {γ : Weight n}
theorem signed_val (i j : Fin d) (x : (L.power d).weight γ) :
    (L.signedSwap γ ε i j x).val = (ε:ℂ) • L.shuffle (swap i j) x.val := rfl

theorem signed_permutations (L : Space n) (γ : Weight n) (he : ε = 1 ∨ ε = -1) :
    Hermitian.Permutations (d := d) (L.signedSwap γ ε) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold signedSwap
    simp only [swap_comm i j]
  · intro i j x
    apply Subtype.ext
    rw [signed_val,signed_val,map_smul,shuffle_product,swap_mul_self,shuffle_one]
    rcases he with rfl|rfl <;> simp
  · intro i j k l x
    apply Subtype.ext
    simp only [signed_val,map_smul]
    rw [shuffle_swap]

end Space
end Upq.Angular
