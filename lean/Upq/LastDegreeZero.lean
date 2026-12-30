import Upq.DualDegreeZero
import Upq.SmallerCover
import Upq.DualLiftRadical

/-! # The last-row covering property in degree zero -/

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

theorem last_degree_zero (hf : b = x.γ) :
    (A.prepend x 0).DualCover M a := by
  intro s hs w hw
  rw [prepend_γ,← hf] at hw
  obtain ⟨v,hv,rfl⟩ := F.degree_zero_preimage hl hm hw
  obtain ⟨y,hy,hy'⟩ := smaller_cover ha hl.rational hp hq s hs v hv
  refine ⟨F.toHeadMap.dualLift hm.rational 0 y,?_,?_⟩
  · rw [prepend_γ,← hf]
    exact F.toHeadMap.dualHead.weight hy
  · rw [F.toHeadMap.dualLift_degree_zero hm.rational,← map_smul,← map_add,← map_sub]
    have hr : A.Q L a y + (s:ℂ) • y - v ∈ L.contragredient.weight A.γ :=
      Submodule.sub_mem _ (Submodule.add_mem _ (A.Q_weight hl.rational hy _)
        (Submodule.smul_mem _ _ hy)) hv
    exact dualLift_radical ha hb he hl.rational hm.rational F.toHeadMap hp ht (d := 0)
      (by simpa using hf) (q := A.Q L a y + (s:ℂ) • y - v) ⟨hr,fun i ↦ i.elim0⟩ hy'

end Order
end Upq.Angular
