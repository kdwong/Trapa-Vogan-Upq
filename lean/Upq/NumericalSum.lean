import Upq.ExtraSum

/-! # The scalar in the product of numerical interchanges -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)


def factor (J : Fin (d+1) → Fin (d+1) → Module.End ℂ V) (t : ℝ) (i : Fin d) :=
  numerical (J 0 i.succ) (t+i.val)

def segmentValue (J : Fin (d+1) → Fin (d+1) → Module.End ℂ V) (t : ℝ) (k : ℕ) (l : List (Fin d)) (x : V) :=
  ((t:ℂ) + k) • x + (l.map fun i ↦ J 0 i.succ x).sum

include h

theorem extra_step (t : ℝ) (i : Fin d) (l : List (Fin d)) (hi : i ∉ l) {x : V}
    (hx : x ∈ Fixed (tail J)) :
    factor J t i (segmentValue J t (i.val+1) l x) =
    ((t:ℂ) + ↑(i.val+1 : ℕ)) • segmentValue J t i.val (i :: l) x := by
  have he : J 0 i.succ (l.map fun j ↦ J 0 j.succ x).sum = (l.map fun j ↦ J 0 j.succ x).sum := by
    rw [map_list_sum,List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    exact fun j hj ↦ h.extra_distinct hx (fun e ↦ hi (e ▸ hj))
  rw [factor,numerical_apply,segmentValue,segmentValue,map_add,map_smul,he,List.map_cons,List.sum_cons,
    Complex.ofReal_add,Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one]
  module

theorem suffix_factor {t : ℝ} (ht : ∀ k : ℕ, k ≤ d → (t:ℂ)+k ≠ 0) (k : ℕ) (hk : k ≤ d) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Fixed (tail J),
      (((List.finRange d).drop k).map (factor J t)).prod x =
        c • segmentValue J t k ((List.finRange d).drop k) x := by
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨((t:ℂ)+d)⁻¹,inv_ne_zero (ht _ le_rfl),fun x _ ↦ ?_⟩
    rw [List.drop_eq_nil_of_le (show (List.finRange d).length ≤ d by simp)]
    simp [segmentValue,inv_smul_smul₀ (ht _ le_rfl)]
  | of_succ k hk ih =>
    obtain ⟨c,hc,he⟩ := ih
    let i : Fin d := ⟨k,hk⟩
    have hl : (List.finRange d).drop k = i :: (List.finRange d).drop (k+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hk),List.getElem_finRange]
      rfl
    have hn := (List.nodup_finRange d).sublist (List.drop_sublist k _)
    rw [hl,List.nodup_cons] at hn
    refine ⟨c*((t:ℂ)+↑(k+1:ℕ)),mul_ne_zero hc (ht _ hk),fun x hx ↦ ?_⟩
    rw [hl,List.map_cons,List.prod_cons,Module.End.mul_apply,he x hx,map_smul,
      h.extra_step t i _ hn.1 hx,smul_smul]

theorem scalar_factor {t : ℝ} (ht : ∀ k : ℕ, k ≤ d → (t:ℂ)+k ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Fixed (tail J), ((List.finRange d).map (factor J t)).prod x =
      c • numerical (extraSum J) t x := by
  obtain ⟨c,hc,he⟩ := h.suffix_factor ht 0 (Nat.zero_le _)
  refine ⟨c,hc,fun x hx ↦ ?_⟩
  simpa only [List.drop_zero,segmentValue,Nat.cast_zero,add_zero,← List.sum_toFinset _
    (List.nodup_finRange d),List.toFinset_finRange,numerical_apply,extraSum,LinearMap.sum_apply]
    using he x hx

end Fusion
end Upq.Hermitian
