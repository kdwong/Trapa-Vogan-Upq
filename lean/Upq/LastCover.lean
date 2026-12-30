import Upq.DualLiftRadical
import Upq.LastIntertwining
import Upq.DualCover

/-! # The last-row covering property in positive degree -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
variable (ha : A.Presents D) (hb : ∀ i, A.γ i ≤ x.γ)
    (he : (A.prepend x 0).Presents (x ::ₘ D)) (hl : L.Simple δ)
    (hm : M.Simple (frontWeight δ b)) (F : L.HeadFace M b)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D (x.v+1))
    (hq : Opposition.polynomial (dual D) a)

include ha hb he hl hm F hp ht hq

theorem last_cover (hmix : A.mixedSign (L.power d) (x.v+1:ℤ) a)
    (hh : 0 < (n:ℤ)+a+x.v) (hv : 0 < a+x.u) (hf : b = x.γ + ↑(d+1:ℕ)) :
    (A.prepend x 0).DualCover M a := by
  intro s hs w hw
  have e : x.γ = b-↑(d+1:ℕ) := by omega
  rw [prepend_γ,e] at hw
  obtain ⟨r,hr,q,hq',rfl⟩ := F.last_preimage hl hm hw
  obtain ⟨p,hp',y,hy,h₀,h₁⟩ := last_solve ha hl.rational hp ht hq hmix hh hv hf hs hr hq'
  refine ⟨F.toHeadMap.lastLift hm.rational d p y,?_,?_⟩
  · rw [prepend_γ,e]
    exact F.toHeadMap.lastLift_weight hm.rational hp' hy
  · rw [last_intertwining ha hl.rational hp ht hm.rational F.toHeadMap hh hf hp' hy,
      last_residual hm.rational F.toHeadMap s (a := a) (x := x) (A := A) h₀]
    have h₂ := secondColumn_mem ha hl.rational hp ht hh hf hp' hy
    exact dualLift_radical ha hb he hl.rational hm.rational F.toHeadMap hp ht hf
      (Submodule.sub_mem _ (Submodule.add_mem _ h₂ (Submodule.smul_mem _ _ hy)) hq') h₁

end Order
end Upq.Angular
