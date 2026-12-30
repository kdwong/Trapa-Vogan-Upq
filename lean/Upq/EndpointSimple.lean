import Upq.EndpointImage
import Upq.InducedTransfer
import Upq.AuxiliaryTypes

/-! # Proposition 12.2 for the marked first angular coordinate -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order
variable {k : Fin (n+1)}
    (ha : A.Presents D) (hh : ∀ i, A.γ i ≤ x.γ) (hp : (A.prepend x k).Presents (x ::ₘ D))
    (hD : Opposition.positive D) (hP : Opposition.polynomial D (x.v+1))
include ha hh hp hD hP

theorem front_injective {δ : Weight (n+1)} (hm : M.Simple δ) {s : ℝ} (hs : 0 < s) :
    ∀ z ∈ M.defining.weight (frontWeight A.γ x.γ),
      A.returning M.defining x.u x.v (A.labelsFrom k)
        ((A.prepend x 0).P M x.v z + (s:ℂ) • z) = 0 →
      A.returning M.defining x.u x.v (A.labelsFrom k) z = 0 := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  by_cases hb : δ 0 < x.γ
  · intro z hz he
    have he' := top_component (A := A.prepend x 0) hm (by rw [prepend_γ,front_zero]; exact hb)
      (v := z) (by rw [prepend_γ]; exact hz) x.v
    rw [prepend_zero,sub_self,mul_zero,Complex.ofReal_zero,zero_smul] at he'
    rw [he',zero_add,map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left hs'
  let τ : Weight n := fun i ↦ δ i.succ
  have hτ : Antitone τ := fun _ _ h ↦ hm.dominant (Fin.succ_le_succ_iff.mpr h)
  have hm' : M.Simple (frontWeight τ (δ 0)) := by
    rw [show frontWeight τ (δ 0) = δ by funext i; cases i using Fin.cases <;> simp [τ]]
    exact hm
  obtain ⟨L,hl⟩ := Space.External.simple hτ
  obtain ⟨F⟩ := hl.headFace hm'
  let d := (δ 0 - x.γ).toNat
  have hd : δ 0 = x.γ + d := by unfold d; omega
  apply shifted_image hs' _ (fun _ hz ↦ return_polynomial ha (presents_split hh hp)
    hm.rational hz x.v)
  · exact fun _ hz ↦ endpoint_image ha hh hp hD hP hl hm' F hd hs hz
  · rw [← A.prepend_γ x 0]
    exact fun _ hz ↦ (A.prepend x 0).P_weight hm.rational x.v hz

theorem endpoint_simple (hp' : Opposition.positive (x ::ₘ D)) {δ : Weight (n+1)}
    (hm : M.Simple δ) : (A.prepend x k).PolyNonnegative M x.v := by
  refine poly_of_comparison hp hm.rational _ (hp' _ hp _ hm.rational.defining)
    (A.throughCut x k M.defining) (fun _ hy ↦ (cutFamily ha hh hp).radical hp hm.rational.defining hy) ?_
  intro s hs y hy he
  rw [throughCut,Module.End.mul_apply,map_add,map_smul,approach_polynomial hh hp hm.rational hy] at he
  exact front_injective ha hh hp hD hP hm hs _ (approach_weight hm.rational.defining hy) he

end Order
end Upq.Angular
