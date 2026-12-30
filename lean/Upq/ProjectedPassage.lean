import Upq.ColumnCasimir
import Upq.LinearSum
import Upq.TravelForm

/-! # Projected passages for successive numbers of defining factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space

def projected (A : Order n) (M : Space (n+1)) (u v : Weight n) (a c : ℤ) (d : ℕ) :=
  M.Z A.γ (a+c) (passage u v a c) A.labels d

variable (hm : M.Rational)
include hm
theorem projected_K (A : Order n) (u v : Weight n) (a c : ℤ) (x : (M.power (d+1)).V) :
    M.component 0 (A.projected M.defining u v a c d (M.peel M.defining (M.K (a+c)) d x)) =
      A.projected M u v a c (d+1) ((M.power d).K (a+c) x + (d:ℂ) • x) := by
  unfold projected
  rw [peel_K,Z_rebase _ _ _ _ hm,map_add,map_sum,map_add,map_smul]
  simp only [Z_shuffle _ _ _ _ hm,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

variable (hg : u+v = A.γ) (ht : AdmissibleTravel A.γ (a+c) (passage u v a c))
include ht

theorem projected_insert {y : (M.power d).V}
    (hy : y ∈ (M.power d).weight (frontWeight A.γ (a+c))) :
    A.projected M u v a (c+1) (d+1) ((M.power d).insertAt 0 y) =
      A.projected M u v a c d y := by
  have he : passage u v a (c+1) = fun i ↦ passage u v a c i-1/2 := by
    simpa using passage_add u v a c 1
  unfold projected
  rw [he,← add_assoc]
  exact Z_insert hm ht A.labels_nodup hy

include hg
theorem projected_up {x : (M.power (d+1)).V}
    (hx : x ∈ (M.power (d+1)).weight (frontWeight A.γ (a+c))) :
    A.projected M u v a c (d+1)
      ((A.prepend (pair a c) 0).up (M.power d) (frontWeight v c) c x) = 0 := by
  rw [projected,Z_apply,entry_next]
  change M.entry (0 : Indices d (n+1)) ((M.power d).component 0
    ((M.power d).defining.travel _ _ _ _ _)) = 0
  rw [travel_up hg ht (hm.power d) hx,map_zero]

end Order
end Upq.Angular
