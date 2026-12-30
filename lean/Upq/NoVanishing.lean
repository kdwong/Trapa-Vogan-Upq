import Upq.TriangularEigenvector

/-! # Exclusion of the joint eigenvector in Lemma 11.1 -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Order
variable {x : L.Bundle} {z : ℝ} {b : ℤ} {μ : ℂ}
open scoped Classical

theorem end_inequality (ha : A.Presents D) (hb : AtMost b D)
    {i j : Fin n} (hij : A.σ.symm i ≤ A.σ.symm j) :
    A.lowerEnd i + A.upperEnd j ≤ b := by
  have h := ha.2.2 hij
  simp only [Function.comp_apply,Equiv.apply_symm_apply,ν,Row.radius] at h
  have hd : (A.row j).diameter ≤ (A.row i).diameter := by
    exact_mod_cast (show ((A.row j).diameter : ℝ) ≤ (A.row i).diameter by linarith)
  have h₁ := hb _ (row_mem ha i)
  have h₂ := hb _ (row_mem ha j)
  unfold Row.diameter at hd
  unfold Row.γ at h₁ h₂
  unfold upperEnd lowerEnd
  omega

theorem no_joint_vector (ha : A.Presents D) (hb : AtMost b D)
    (hx : x ∈ L.defining.weight A.γ) (hk : L.K b x = 0)
    (he : A.down L A.lowerEnd z (A.up L A.upperEnd z x) = μ • x) : x = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := first_support A hn
  obtain ⟨j,hj⟩ := last_support A hn
  have h₁ := down_at_first ha hb hi he hx hk
  have h₂ := A.adjoint_sum hx b z
  rw [h₁,hk,add_zero] at h₂
  have e := congrArg (L.component j) h₂
  rw [map_add,up_at hj.2,map_smul,map_smul,← add_smul] at e
  have h₃ := smul_left_injective ℂ hj.1 e
  have h : (A.lowerEnd i:ℂ) + A.upperEnd j = b+1 := by linear_combination -h₃
  have h' : A.lowerEnd i + A.upperEnd j = b+1 := by exact_mod_cast h
  have hij : A.σ.symm i ≤ A.σ.symm j := le_of_not_gt fun h ↦ hj.1 (hi.2 _ h)
  have hh := end_inequality ha hb hij
  omega

end Order
end Upq.Angular
