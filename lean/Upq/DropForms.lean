import Upq.DropMaps

/-! # The subspace on which the two forms agree up to the marked scalar -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A B : Order n} {D R : Rows} {L M : Space n} {j : Fin n}
namespace Drop
variable {S : Drop A B j} {x y : L.Bundle} {v w : L.V}

def compareSpace (S : Drop A B j) (L : Space n) : Submodule ℂ L.V where
  carrier := {v | ∃ x, S.Linked L x v ∧ ∀ y w, S.Linked L y w →
    ⟪A.H L.defining (A.adjugate L (S.v j) y),x⟫_ℂ = (S.factor:ℂ) * ⟪B.H L w,v⟫_ℂ}
  zero_mem' := ⟨0,.zero _ _,by simp⟩
  add_mem' := by
    rintro v w ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun p q h ↦ by
      rw [inner_add_right,inner_add_right,he p q h,hf p q h,mul_add]⟩
  smul_mem' := by
    rintro c v ⟨x,hx,he⟩
    exact ⟨c • x,hx.smul c,fun p q h ↦ by
      rw [inner_smul_right,inner_smul_right,he p q h,mul_left_comm]⟩

theorem lowest (S : Drop A B j) (ha : A.Presents D) (hb : B.Presents R) (hl : L.Simple B.γ)
    (hv : v ∈ L.weight B.γ) : v ∈ S.compareSpace L := by
  have hu : L.Simple (A.γ-box j) := S.gamma ▸ hl
  obtain ⟨x,hx,hk,he⟩ := hu.prescribed ha.2.1 (show v ∈ L.weight (A.γ-box j) by rwa [← S.gamma])
  have hr := hl.rational
  have hf := hl.kill_highest hv
  refine ⟨x,⟨hx,hv,?_⟩,?_⟩
  · rw [S.X.marked ha S.old S.first S.condition hu hx hk,he,S.Y.fixes hr _ hv hf]
    rfl
  intro y w h
  have hw := adjugate_weight hr h.source (S.v j)
  rw [hermitian ha hr.defining hw hx,fixes_highest ha hr.defining hx hk,
    hermitian hb hr h.target hv,fixes_highest hb hr hv hf,← inner_conj_symm _ x,
    ← S.X.projection hr.defining x hx hk,h.same,inner_smul_right,insert_inner,he,
    S.Y.projection hr v hv hf,map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem nonnegative (ha : A.Presents D) (hb : B.Presents R)
    (hp : A.AdjPositive (S.v j)) (hl : L.Rational) (hv : v ∈ S.compareSpace L) :
    0 ≤ (⟪B.H L v,v⟫_ℂ).re := by
  obtain ⟨x,hx,he⟩ := hv
  have h := hp L hl _ hx.source
  rw [he _ _ hx,Complex.re_ofReal_mul] at h
  exact nonneg_of_mul_nonneg_right h (S.positive ha hb hp)

end Drop
end Upq.Angular.Order
