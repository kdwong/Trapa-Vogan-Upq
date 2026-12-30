import Upq.LowerWord

/-! # The map of lowerings factors through the symmetric power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

variable (hm : M.Rational)
include hm

theorem lower_permute (a : Indices d n) (σ : Perm (Fin d)) :
    M.lowerWord (a ∘ σ) = M.lowerWord a := by
  have hp : ((List.finRange d).map σ).Perm (List.finRange d) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange d).map σ.injective)
      (List.nodup_finRange d)).mpr
    intro i
    exact ⟨fun _ ↦ List.mem_finRange i,fun _ ↦ List.mem_map.mpr
      ⟨σ.symm i,List.mem_finRange _,apply_symm_apply _ _⟩⟩
  unfold lowerWord
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  have he := hp.map (fun k ↦ M.E (a k).succ 0)
  rw [List.map_map] at he
  exact he.prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall
    (fun _ _ ↦ lower_commute hm _ _)))

theorem LayerMap.φ_shuffle (F : LayerMap L M b) (σ : Perm (Fin d)) (x : (L.power d).V) :
    F.φ hm d (L.shuffle σ x) = F.φ hm d x := by
  apply ext_inner_left ℂ
  intro v
  have h : L.shuffle σ⁻¹ (adjoint (F.φ hm d) v) = adjoint (F.φ hm d) v := by
    apply L.elementary_ext
    intro a w
    rw [L.shuffle_adjoint,inv_inv,L.shuffle_elementary,adjoint_inner_left,adjoint_inner_left,
      F.φ_elementary,F.φ_elementary,lower_permute hm]
  rw [← adjoint_inner_left (F.φ hm d),← adjoint_inner_left (F.φ hm d)]
  have he := L.shuffle_adjoint σ⁻¹ (adjoint (F.φ hm d) v) x
  rw [inv_inv,h] at he
  exact he.symm

end Upq.Angular.Space
