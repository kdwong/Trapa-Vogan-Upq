import Upq.ExtraSolve
import Upq.CompactFusion
import Upq.SymmetricWeight
import Upq.ColumnCasimir

/-! # One extra defining position in the tensor power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Space

def tailWeight (L : Space n) (d : ℕ) (η : Weight n) : Submodule ℂ (L.power (d+1)).V where
  carrier := {w | w ∈ (L.power (d+1)).weight η ∧
    ∀ i j : Fin d, i ≠ j → L.shuffle (swap i.succ j.succ) w = w}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ ↦ map_zero _⟩
  add_mem' := by
    rintro u v ⟨hu,h⟩ ⟨hv,k⟩
    exact ⟨Submodule.add_mem _ hu hv,fun i j hij ↦ by rw [map_add,h i j hij,k i j hij]⟩
  smul_mem' := by
    rintro a u ⟨hu,h⟩
    exact ⟨Submodule.smul_mem _ a hu,fun i j hij ↦ by rw [map_smul,h i j hij]⟩

def transferSum (L : Space n) (d : ℕ) : Module.End ℂ (L.power (d+1)).V :=
  1 + ∑ i : Fin d, L.shuffle (swap 0 i.succ)

theorem transferSum_apply (L : Space n) (w : (L.power (d+1)).V) :
    L.transferSum d w = w + ∑ i : Fin d, L.shuffle (swap 0 i.succ) w := by
  simp only [transferSum,LinearMap.add_apply,Module.End.one_apply,LinearMap.sum_apply]

theorem tail_fixed {w : (L.power (d+1)).weight η} :
    w ∈ Fusion.Fixed (Fusion.tail (L.signedSwap η 1)) ↔ w.val ∈ L.tailWeight d η := by
  constructor
  · exact fun h ↦ ⟨w.property,fun i j hij ↦ by
      have he := congrArg Subtype.val (h i j hij)
      rw [Fusion.tail,signed_val,Complex.ofReal_one,one_smul] at he
      exact he⟩
  · intro h i j hij
    apply Subtype.ext
    rw [Fusion.tail,signed_val,Complex.ofReal_one,one_smul,h.2 i j hij]

theorem transfer_val (w : (L.power (d+1)).weight η) :
    (Fusion.symmetrize (L.signedSwap η 1) w).val = L.transferSum d w.val := by
  rw [Fusion.symmetrize_apply,Submodule.coe_add,Submodule.coe_sum,transferSum_apply]
  apply congrArg (w.val + ·)
  exact sum_congr rfl fun i _ ↦ by rw [signed_val,Complex.ofReal_one,one_smul]

theorem rebase_symmetric {w : (L.power (d+1)).V} (hw : w ∈ L.tailWeight d η) :
    L.rebase d w ∈ L.defining.symWeight d η := by
  refine ⟨L.rebase_weight hw.1,fun i j hij ↦ ?_⟩
  rw [Complex.ofReal_one,one_smul,rebase,← peel_swap,hw.2 i j hij]

end Space
end Upq.Angular
