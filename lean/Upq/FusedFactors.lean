import Upq.RisingSymmetry

/-! # Factorization of the product on the symmetric power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

variable (ha : A.Presents D) (hl : L.Rational)
include ha hl

theorem commute_later {l : List (Fin (d+1))} (hi : i ∉ l) (hx : x ∈ (L.power (d+1)).weight A.γ)
    (z : ℝ) (t : Fin (d+1) → ℝ) :
    A.reverse.line L A.lowerEnd i z (A.sublines L A.upperEnd t l x) =
      A.sublines L A.upperEnd t l (A.reverse.line L A.lowerEnd i z x) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [sublines_apply,sublines_apply,← opposite_commute ha hl (Ne.symm hi.1)
      (A.sublines_weight L A.upperEnd t l hl hx),ih hi.2]

theorem factors_list {l : List (Fin (d+1))} (hn : l.Nodup)
    (hx : x ∈ (L.power (d+1)).weight A.γ) (t : Fin (d+1) → ℝ) :
    (l.map fun i ↦ A.position L i (t i)).prod x =
      A.sublines L A.upperEnd t l (A.reverse.sublines L A.lowerEnd t l x) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.nodup_cons] at hn
    have hv : A.reverse.sublines L A.lowerEnd t l x ∈ (L.power (d+1)).weight A.γ :=
      A.reverse.sublines_weight L _ _ _ hl hx
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,ih hn.2,position_factors,
      commute_later ha hl hn.1 hv,sublines_apply,sublines_apply]

theorem fused_factors {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) (z : ℝ) :
    A.fused L z 1 d x =
      A.rising L A.upperEnd z d (A.reverse.rising L A.lowerEnd z d x) := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [fused,rising,rising,lines,lines]
    simp only [List.ofFn_eq_map,one_mul]
    exact factors_list ha hl (List.nodup_finRange _) hx (fun i ↦ z+i.val)

end Order
end Upq.Angular
