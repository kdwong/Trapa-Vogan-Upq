import Upq.AngularCut
import Upq.FirstLabel

/-! # Relabeling the marked row inside an angular tie -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {B C : Order (n+1)} {D : Rows}
variable {x y : Row} {i j k : Fin (n+1)} {r s b : ℤ}
namespace Order

theorem CutAt.original (h : A.CutAt x.γ j) (ha : A.Presents D) :
    ∃ C : Order (n+1), C.Presents (x ::ₘ D) ∧ C.row = (A.adjoinAt x j 0).row := by
  obtain ⟨C,he,hc⟩ := Order.present (A.adjoinAt x j 0).row
    (h.dominant ha.2.1 (Or.inl rfl) _)
  exact ⟨C,by rwa [show Finset.univ.val.map (A.adjoinAt x j 0).row = x ::ₘ D
    by rw [← rows,adjoin_rows,ha.1]] at hc,he⟩

theorem CutAt.after (h : A.CutAt b j) (ha : A.Presents D) (hy : y.γ = b-1)
    (hb : (A.adjoinAt y i k).Presents (y ::ₘ D)) :
    (A.adjoinAt y j k).Presents (y ::ₘ D) ∧
      ∃ π, (A.adjoinAt y i k).Relabel (A.adjoinAt y j k) π := by
  have he (l) : (A.adjoinAt y j k).row ((A.adjoinAt y j k).σ l) =
      (A.adjoinAt y i k).row ((A.adjoinAt y i k).σ l) := by
    rcases k.eq_self_or_eq_succAbove l with e|⟨a,e⟩ <;> simp [e]
  refine ⟨⟨by rw [adjoin_rows,ha.1],h.dominant ha.2.1 (.inr hy) _,?_⟩,relabel_iff.mpr he⟩
  intro a c hle
  simp only [Function.comp_apply,ν,he]
  exact hb.2.2 hle

theorem starts_swap (B : Order (n+1)) (j : Fin (n+1)) :
    (B.reorder (swap 0 j)).Starts j := by
  unfold Starts labels
  rw [List.finRange_succ,List.map_cons]
  rw [show (B.reorder (swap 0 j)).σ 0 = j from swap_apply_left _ _]
  exact ⟨_,rfl⟩

end Order
end Upq.Angular
