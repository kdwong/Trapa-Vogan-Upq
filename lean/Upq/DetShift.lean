import Upq.DetKernel
import Upq.Rectangular

/-! # Excluding negative eigenvalues, including when the product in (105) is zero -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace DetOrder
variable (Y : DetOrder A B g a b)
variable (X : SignedMap A Y.σ Y.u Y.v) {x : M.Bundle}

theorem old_shift (hb : B.Presents D) (hm : M.Rational) (hp : Opposition.positive D)
    {z : ℝ} (hac : 0 ≤ (z-(a-b))*(z+a+g)) (hP : B.PolyNonnegative (M.subrank Y.S.old) z)
    (s : ℝ) (hs : 0 < s) (hx : x ∈ M.defining.weight A.γ)
    (h : (A.reorder Y.σ).blockHighest g M.defining x)
    (he : B.H (M.defining.subrank Y.S.old) ((A.reorder Y.σ).oriented M Y.u Y.v z x +
      (s:ℂ) • x) = 0) : B.H (M.defining.subrank Y.S.old) x = 0 := by
  let N := M.subrank Y.S.old
  let q := M.restrictBundle Y.S.old x
  let R := Y.S.R M
  let T := Y.S.T M
  have hn := hm.subrank Y.S.inj_old
  obtain ⟨_,hq⟩ := Y.S.wt_defining hx
  have hR : 0 ≤ (⟪B.H N.defining (T (R q)),q⟫_ℂ).re := by
    rw [Y.S.HT hm,← inner_conj_symm _ q,← Y.S.RT hm,inner_conj_symm,
      (M.subrank Y.S.head).bundle_inner,Complex.re_sum]
    refine sum_nonneg fun i _ ↦ hp B hb N hn _ ?_
    intro j
    dsimp only [N,R,q]
    rw [FrontSplit.R_apply,Y.S.contract_equivariant hm,hq,map_smul]
  rw [Y.S.H_zero hm] at he ⊢
  obtain ⟨h₁,h₂⟩ := he
  obtain ⟨he,hf⟩ := Y.matrix hm hx h z
  rw [map_add,map_smul,he] at h₁
  rw [map_add,map_smul,hf] at h₂
  have hel := Hermitian.rectangle_eliminate (Y.S.HT hm) h₁ h₂
  have hz := Hermitian.rectangle_null hac hs (hP _ hq) (hp B hb _ hn.defining _ hq) hR hel
  have hq₀ := (hp B hb _ hn.defining).null hb hn.defining hq hz
  refine ⟨Hermitian.rectangle_first hac hs h₁ ?_,hq₀⟩
  rw [Y.S.FR hm,hq₀,map_zero]

end DetOrder
end Upq.Angular.Order
