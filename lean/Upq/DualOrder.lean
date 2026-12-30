import Upq.DualExchange
import Upq.CompactSigns

/-! # Reversing the angular order and preserving the order of radii -/

noncomputable section
namespace Upq.Angular
open Multiset
variable {n : ℕ}

@[simp] theorem Row.radius_dual (x : Row) : x.dual.radius = x.radius := by
  unfold Row.radius Row.diameter Row.dual
  congr 2
  dsimp
  omega

namespace Order
variable (A : Order n)

def reflected : Order n where
  row i := (A.row i.rev).dual
  σ := A.σ.trans Fin.revPerm

@[simp] theorem γ_reflected : A.reflected.γ = opposite A.γ := by
  funext i
  simp [reflected,γ,opposite]

theorem rows_reflected : A.reflected.rows = dual A.rows := by
  have he : Multiset.map (fun i : Fin n ↦ i.rev) Finset.univ.val = Finset.univ.val := by
    exact congrArg Finset.val (Finset.map_univ_of_surjective
      (f := (Fin.revPerm (n := n)).toEmbedding) Fin.revPerm.surjective)
  calc
    A.reflected.rows = Multiset.map (Row.dual ∘ A.row)
        (Multiset.map (fun i : Fin n ↦ i.rev) Finset.univ.val) := by rw [map_map]; rfl
    _ = dual A.rows := by rw [he,dual,rows,map_map]

@[simp] theorem σ_reflected (i : Fin n) : A.reflected.σ i = (A.σ i).rev := rfl

@[simp] theorem ν_reflected (i : Fin n) : A.reflected.ν i.rev = A.ν i := by
  simp [ν,reflected]

theorem Presents.reflect {A : Order n} {D : Rows} (h : A.Presents D) :
    A.reflected.Presents (dual D) := by
  refine ⟨by rw [rows_reflected,h.1],by rw [γ_reflected]; exact opposite_antitone h.2.1,?_⟩
  intro i j hij
  simp only [Function.comp_apply,σ_reflected,ν_reflected]
  exact h.2.2 hij

def Crossing.reflect (c : Crossing n) : Crossing n := ⟨c.i.rev,c.j.rev,c.x⟩

theorem word_reflected : A.reflected.word = A.word.map Crossing.reflect := by
  have ho (i : Fin n) : A.reflected.outward i = Crossing.reflect ∘ A.outward i := by
    funext j
    simp [outward,Crossing.reflect]
  have hi (i : Fin n) : A.reflected.inward i = Crossing.reflect ∘ A.inward i := by
    funext j
    simp [inward,Crossing.reflect]
  rw [word,word,List.map_flatMap]
  congr 1
  funext i
  simp only [sweep,ho,hi,List.map_append,List.map_map]

theorem opposite_product (L : Space n) (hl : L.Rational) (w : List (Crossing n))
    (x : L.V) (hx : x ∈ L.weight A.γ) :
    A.reflected.operator L.reflected (w.map Crossing.reflect) x = A.operator L w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [List.map_cons,operator,operator,Module.End.mul_apply,Module.End.mul_apply,γ_reflected]
    change A.reflected.operator L.reflected _
      (L.reflected.exchange (opposite A.γ) c.i.rev c.j.rev c.x x) = _
    rw [hl.exchange_opposite _ _ _ hx]
    exact ih _ (hl.exchange_stable _ _ _ hx)

theorem opposite_H (L : Space n) (hl : L.Rational) (x : L.V) (hx : x ∈ L.weight A.γ) :
    A.reflected.H L.reflected x = A.H L x := by
  rw [H,H,word_reflected,A.opposite_product L hl _ x hx]

end Order
end Upq.Angular
