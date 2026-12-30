import Upq.LayerEntries

/-! # Inclusion of the old labels commutes with every permutation -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace LayerMap
variable (F : LayerMap L M b)

theorem expand_shuffle (σ : Perm (Fin d)) (x : (L.power d).V) :
    (F.expand d).f (L.shuffle σ x) = M.shuffle σ ((F.expand d).f x) := by
  apply M.entries_ext
  intro a
  rw [M.entry_shuffle]
  rcases labels_cases a with ⟨j,rfl⟩|⟨i,hi⟩
  · rw [F.expand_old,L.entry_shuffle,Function.comp_assoc,F.expand_old]
  · rw [F.expand_zero _ _ i hi,F.expand_zero _ _ (σ.symm i)
      (by rw [Function.comp_apply,apply_symm_apply,hi])]

end LayerMap
end Upq.Angular.Space
