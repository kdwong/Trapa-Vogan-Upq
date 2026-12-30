import Upq.BlockBound
import Upq.OppositionForm

/-! # A prescribed component of a compact highest vector -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space

theorem Simple.highest_multiple (hl : L.Simple γ) {v w : L.V}
    (hv : v ∈ L.weight γ) (hn : v ≠ 0) (hw : w ∈ L.weight γ) : ∃ c : ℂ, w = c • v := by
  let z : L.weight γ := ⟨v,hv⟩
  have hz : z ≠ 0 := fun h ↦ hn (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp (External.highestLine hl) ⟨w,hw⟩
  exact ⟨c,congrArg Subtype.val hc.symm⟩

theorem Simple.prescribed (ha : Antitone γ) (hl : L.Simple (γ-box j))
    {v : L.V} (hv : v ∈ L.weight (γ-box j)) :
    ∃ w ∈ L.defining.weight γ, (∀ i k, i < k → L.defining.E i k w = 0) ∧ L.component j w = v := by
  obtain ⟨w,hw,hn,hk⟩ := Opposition.highest_exists ha hl
  obtain ⟨c,rfl⟩ := hl.highest_multiple ((L.defining_weight _ _).mp hw j)
    (greatest_component ha hl hw hk hn).1 hv
  exact ⟨c • w,Submodule.smul_mem _ c hw,fun i k h ↦ by rw [map_smul,hk i k h,smul_zero],
    map_smul _ _ _⟩

theorem Simple.by_highest_inner (hl : L.Simple γ) {v w w' : L.V}
    (hv : v ∈ L.weight γ) (hn : v ≠ 0) (hw : w ∈ L.weight γ) (hw' : w' ∈ L.weight γ)
    (he : ⟪v,w⟫_ℂ = ⟪v,w'⟫_ℂ) : w = w' := by
  obtain ⟨c,rfl⟩ := hl.highest_multiple hv hn hw
  obtain ⟨b,rfl⟩ := hl.highest_multiple hv hn hw'
  rw [inner_smul_right,inner_smul_right] at he
  rw [mul_right_cancel₀ (mt inner_self_eq_zero.mp hn) he]

end Space
end Upq.Angular
