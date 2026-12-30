import Upq.CompressedStep
import Upq.TopComponent
import Upq.SplitHead

/-! # The two possible positions of the subtraction in the initial block -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Filter Topology Hermitian
variable {δ : Weight n} {b t : ℤ} {s : ℝ}
variable {x : Row} {k : Fin (n+1)} {ε : Weight (n+1)}

theorem compressed_top {B : Order (n+1)} (hm : M.Simple ε)
    (hb : ε 0 < B.γ 0) (hu : (B.row 0).u < t) (b : ℤ) : B.CompressedLimit M b t := by
  intro s ht r hr hn ho p hp q hq y hy
  have he (i) : y i = (firstTerm (B.row 0) (s+r i):ℂ) • M.K b p := by
    apply ((ho i).off B).injective M
    rw [hy,map_smul,top_component hm hb (Space.K_weight hm.rational hp b),smul_smul,
      ← Complex.ofReal_mul,firstTerm,← mul_inv,inv_mul_cancel₀,Complex.ofReal_one,one_smul]
    exact mul_ne_zero (sub_ne_zero.mpr (ho i _)) (sub_ne_zero.mpr (ho i _))
  have hf := (inverse_factors hu ht hr).1
  apply ResidueLimit.regular hr
  simp only [he,inner_smul_right]
  exact ((Complex.continuous_ofReal.tendsto _).comp hf).mul tendsto_const_nhds

theorem compressed_adjoin (ha : (A.prepend x k).Presents D) (hu : x.u < t)
    (hd : Subtract (A.prepend x k).γ ε) (hm : M.Simple ε)
    (h : ∀ δ, Subtract A.γ δ → ∀ L, L.Simple δ → A.CompressedLimit L x.γ t) :
    (A.prepend x k).CompressedLimit M x.γ t := by
  obtain ⟨hδ,j,rfl⟩ := hd
  induction j using Fin.cases with
  | zero =>
    apply compressed_top hm
    · simp [box]
    · rwa [prepend_zero]
  | succ j =>
    let δ := A.γ - box j
    have he : (A.prepend x k).γ - box j.succ = frontWeight δ x.γ := by
      rw [prepend_γ]
      funext i
      induction i using Fin.cases <;> simp [δ,box,(Fin.succ_ne_zero j).symm]
    rw [he] at hm hδ
    have hd : Subtract A.γ δ := by
      refine ⟨?_,j,rfl⟩
      intro i l hil
      simpa only [front_old] using hδ (Fin.succ_le_succ_iff.mpr hil)
    obtain ⟨L,hl⟩ := Space.External.simple hd.1
    exact compressed_step ha (head_largest ha) hu hl hm (h δ hd L hl)

end Order
end Upq.Angular
