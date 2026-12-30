import Upq.FirstGram
import Upq.FirstDerivative
import Upq.FirstInsert

/-! # Lemma 10.1 and the adjoining auxiliary inequality -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {k : Fin (n+1)} {δ : Weight n}

namespace Order
open Hermitian

theorem first_descent (ha : A.Presents D) (he : Extreme x D) (hb : AtMost x.γ D)
    (hs : (A.prepend x k).Presents (x ::ₘ D)) (F : L.HeadFace M x.γ)
    (hl : L.Simple δ) (hm : M.Simple (frontWeight δ x.γ))
    (ht : (A.prepend x k).Nonnegative M.defining) :
    A.Nonnegative L.defining ∧ A.PolyNonnegative L (x.v+1) := by
  obtain ⟨hk,hc⟩ := first_inequalities ha hb hs F hl hm ht he
  refine ⟨?_,fun p hp ↦ hc.2 ⟨p,hp⟩⟩
  rcases x.valid.eq_or_lt with hv|hv
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := beyond_onto ha hl.rational he p hp
    have h := first_gram ha hb hs F hl hm ht (Submodule.zero_mem _) hq
    simpa only [insertedSquare,square,pairRe,hv,sub_self,zero_mul,map_zero,inner_zero_left,
      Complex.zero_re,zero_add,sub_zero] using h
  · exact fun p hp ↦ (upper_leading ha hl.rational he hb hv hk hc).2 ⟨p,hp⟩

end Order
namespace Opposition

/-- On deleting a first extreme row, both the first tests and the adjacent
polynomial inequality hold on the remaining list. -/
theorem delete_first (he : Extreme x D) (hb : AtMost x.γ D) (ht : tests (x ::ₘ D)) :
    tests D ∧ auxiliary D (x.v+1) := by
  have h : ∀ {n : ℕ} (A : Order n), A.Presents D → ∀ δ, Subtract A.γ δ →
      ∀ L : Space n, L.Simple δ → A.Nonnegative L.defining ∧ A.PolyNonnegative L (x.v+1) := by
    intro n A ha δ hd L hl
    obtain ⟨k,hk⟩ := A.prepend_sorted x ha (fun i ↦ hb _ (ha.1 ▸ A.mem_rows i))
    obtain ⟨M,hm,⟨F⟩⟩ := hl.extendHead (hd.bounded ha hb)
    have hd' := Order.front_subtract (x := x) hd hm.dominant k
    exact Order.first_descent ha he hb hk F hl hm (first_auxiliary ht hk hd' hm)
  refine ⟨tests_iff.mpr (fun A ha δ hd L hl ↦ (h A ha δ hd L hl).1),?_⟩
  intro n A ha δ hd L hl
  rw [Int.cast_add,Int.cast_one]
  exact (h A ha δ hd L hl).2

end Opposition
end Upq.Angular
