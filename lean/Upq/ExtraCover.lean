import Upq.ExtraKernel

/-! # Simultaneous solvability on the compact weight spaces -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order
variable (ha : A.Presents D) (hl : L.Rational)
    (hD : Opposition.positive D) (hP : Opposition.polynomial D (x.v+1))
include ha hl hD hP

theorem transfer_weight {w : (L.power (d+1)).V} (hw : w ∈ L.tailWeight d A.γ) :
    L.transferSum d w ∈ L.symWeight (d+1) A.γ :=
  transfer_mem (fusion hl ha hD hP (Or.inl rfl) d) ⟨⟨w,hw.1⟩,tail_fixed.mpr hw⟩

theorem shorter_vanish {w : (L.power (d+1)).V} (hw : w ∈ L.tailWeight d A.γ)
    (hz : A.H (L.power (d+1)) (A.shorter L (x.v+1:ℤ) d w) = 0) :
    A.twoZeros L x.v d w :=
  two_zeros_of_shorter (fusion hl ha hD hP (Or.inl rfl) d) ⟨⟨w,hw.1⟩,tail_fixed.mpr hw⟩ hz

theorem extra_cover {s : ℝ} (hs : 0 < s) {u : (L.power (d+1)).V}
    (hu : u ∈ L.tailWeight d A.γ) :
    ∃ y ∈ L.tailWeight d A.γ,
      A.twoZeros L x.v d (A.extendedP L x.v x.γ d y + (s:ℂ) • y - u) := by
  have h := fusion hl ha hD hP (Or.inl rfl) d
  have hm : 0 ≤ (x.diameter : ℝ) := by exact_mod_cast sub_nonneg.mpr x.valid
  let w : Fusion.Fixed (Fusion.tail (L.signedSwap (d := d+1) A.γ 1)) :=
    ⟨⟨u,hu.1⟩,tail_fixed.mpr hu⟩
  obtain ⟨y,h₁,h₂⟩ := h.extra_solve (A.extra_regular hl _) hm hs w
  refine ⟨y.val.val,tail_fixed.mp y.property,?_⟩
  have he := two_zeros_val h _ h₁ h₂
  rw [Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_add,Submodule.coe_add,
    extra_value h y x rfl,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower] at he
  exact he

end Order
end Upq.Angular
