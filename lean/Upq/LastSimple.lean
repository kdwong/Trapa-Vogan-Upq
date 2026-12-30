import Upq.LastDegreeZero
import Upq.LastCover

/-! # The last-row argument on each simple compact representation -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
variable (ha : A.Presents D) (hb : ∀ i, A.γ i ≤ x.γ)
    (he : (A.prepend x 0).Presents (x ::ₘ D)) (hp : Opposition.positive D)
    (ht : Opposition.polynomial D (x.v+1)) (hq : Opposition.polynomial (dual D) a)
    (hmix : ∀ N : Space n, N.Rational → A.mixedSign N (x.v+1:ℤ) a)
    (hh : 0 < (n:ℤ)+a+x.v) (hv : 0 < a+x.u)
include ha hb he hp ht hq hmix hh hv

theorem last_simple {η : Weight (n+1)} (hm : M.Simple η) :
    (A.prepend x 0).DualCover M a := by
  by_cases h : η 0 < x.γ
  · intro s hs w hw
    have hz : w = 0 := by
      apply M.bundle_ext
      intro i
      rw [map_zero]
      by_contra hn
      have hc := hm.zero_bound ((M.contragredient_weight _ _).mp hw i) hn
      rw [prepend_γ,Pi.add_apply,front_zero,box] at hc
      split at hc <;> omega
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [hz,map_zero,smul_zero,add_zero,sub_zero,map_zero]
  let τ : Weight n := fun i ↦ η i.succ
  have hτ : Antitone τ := fun _ _ h' ↦ hm.dominant (Fin.succ_le_succ_iff.mpr h')
  have hm' : M.Simple (frontWeight τ (η 0)) := by
    rw [show frontWeight τ (η 0) = η by funext i; cases i using Fin.cases <;> simp [τ]]
    exact hm
  obtain ⟨L,hl⟩ := Space.External.simple hτ
  obtain ⟨F⟩ := hl.headFace hm'
  by_cases h₀ : η 0 = x.γ
  · exact last_degree_zero ha hb he hl hm' F hp ht hq h₀
  let d := (η 0 - x.γ - 1).toNat
  have hd : η 0 = x.γ + ↑(d+1:ℕ) := by unfold d; omega
  exact last_cover ha hb he hl hm' F hp ht hq (hmix _ (hl.rational.power d)) hh hv hd

end Order
end Upq.Angular
