import Upq.CorrectedCommute

/-! # Products of the commuting operators -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

def correctedList (A : Order n) (L : Space n) (u : Weight n) (z : ℝ)
    (l : List (Fin (d+1))) := (l.map fun i ↦ A.corrected L u i z).prod

theorem corrected_cons (A : Order n) (L : Space n) (u : Weight n)
    (z : ℝ) (i : Fin (d+1)) (l : List (Fin (d+1))) (x : (L.power (d+1)).V) :
    A.correctedList L u z (i::l) x = A.corrected L u i z (A.correctedList L u z l x) := by
  rw [correctedList,List.map_cons,List.prod_cons]
  rfl

theorem correctedList_weight (A : Order n) (u : Weight n) (hl : L.Rational)
    (hx : x ∈ (L.power (d+1)).weight η) (z : ℝ) (l : List (Fin (d+1))) :
    A.correctedList L u z l x ∈ (L.power (d+1)).weight η := by
  induction l with
  | nil => exact hx
  | cons j l ih =>
    rw [corrected_cons]
    exact A.corrected_weight L u hl ih _ _

namespace LinearExchange
variable (he : A.LinearExchange u) (hl : L.Rational)
include he hl

theorem commute_list (i : Fin (d+1)) (hx : x ∈ (L.power (d+1)).weight A.γ)
    (z w : ℝ) (l : List (Fin (d+1))) :
    A.corrected L u i z (A.correctedList L u w l x) =
      A.correctedList L u w l (A.corrected L u i z x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [corrected_cons,corrected_cons,
      he.corrected_commute hl _ _ (A.correctedList_weight u hl hx w l),ih]

theorem commute_lists (hx : x ∈ (L.power (d+1)).weight A.γ)
    (z w : ℝ) (l r : List (Fin (d+1))) :
    A.correctedList L u z l (A.correctedList L u w r x) =
      A.correctedList L u w r (A.correctedList L u z l x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [corrected_cons,corrected_cons,ih,
      he.commute_list hl j (A.correctedList_weight u hl hx z l)]

end LinearExchange
end Order
end Upq.Angular
