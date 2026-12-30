import Upq.MarkedFirst
import Upq.ReverseReturn

/-! # Putting a strictly largest radius first after reversal of the angular order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

theorem radius_first {k : Fin (n+1)} (ha : A.Presents D)
    (ht : (A.prepend x k).Presents (x ::ₘ D))
    (hr : ∀ w ∈ D, w.diameter < x.diameter) : k = 0 := by
  by_contra hn
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
  let _ : NeZero n := ⟨by omega⟩
  have h := ht.2.2 (Fin.zero_le i.succ)
  have e : (A.prepend x i.succ).σ 0 = (A.σ 0).succ := by
    have e' := A.prepend_old_label x i.succ 0
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp)] at e'
    exact e'
  simp only [Function.comp_apply,Order.ν,Order.prepend_new_label,Order.prepend_zero,e,
    Order.prepend_old,Row.radius] at h
  have hh := hr _ (ha.1 ▸ A.mem_rows (A.σ 0))
  have : ((A.row (A.σ 0)).diameter:ℝ) < x.diameter := by exact_mod_cast hh
  linarith

theorem reflect_relabel {B C : Order n} {π : Perm (Fin n)} (h : B.Relabel C π) :
    ∃ τ, B.reflected.Relabel C.reflected τ := by
  apply relabel_iff.mpr
  intro i
  change (C.row (C.σ i).rev.rev).dual = (B.row (B.σ i).rev.rev).dual
  rw [Fin.rev_rev,Fin.rev_rev,h.pos,h.row]

theorem reflected_first {B : Order (n+1)} (hs : B.Presents (dual (x ::ₘ D)))
    (hb : AtMost x.γ D) (hr : ∀ w ∈ D, w.diameter < x.diameter) :
    ∃ A : Order n, A.Presents D ∧ (A.prepend x 0).Presents (x ::ₘ D) ∧
      ∃ π, B.Relabel (A.prepend x 0).reflected π := by
  have he := hs.reflect
  rw [dual_dual] at he
  obtain ⟨A,j,k,ha,heq⟩ := mark he
  rw [heq] at he
  obtain ⟨ht,π,hπ⟩ := marked_first ha hb he
  have hk := radius_first ha ht hr
  subst k
  refine ⟨A,ha,ht,?_⟩
  rw [← heq] at hπ
  have h := reflect_relabel hπ
  rwa [B.reflected_twice] at h

end Order
end Upq.Angular
