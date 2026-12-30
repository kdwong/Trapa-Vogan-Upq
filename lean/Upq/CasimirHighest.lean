import Upq.CompactCasimir

/-! # The scalar of the quadratic Casimir on an irreducible compact module -/

noncomputable section
open Finset LinearMap
namespace Upq.Angular
variable {n : ℕ}

def casimirValue (δ : Weight n) : ℂ :=
  (∑ i, (δ i : ℂ) * δ i) +
    ∑ i, ∑ j, if i < j then (δ i : ℂ) - δ j else 0

namespace Space
variable {L : Space n} {δ : Weight n} {x : L.V}
    (h : L.Rational) (hx : x ∈ L.weight δ) (hk : ∀ a b, a < b → L.E a b x = 0)

include h hx hk
theorem quadratic_highest_term (i j : Fin n) :
    L.E i j (L.E j i x) =
      (if i = j then ((δ i : ℂ) * δ i) • x else 0) +
      (if i < j then ((δ i : ℂ) - δ j) • x else 0) := by
  rcases lt_trichotomy i j with hij|hij|hij
  · have hb := h.bracket i j j i x
    rw [hk i j hij,map_zero,sub_zero,if_pos rfl,if_pos rfl,hx,hx,← sub_smul] at hb
    rw [if_neg hij.ne,if_pos hij,zero_add,hb]
  · subst j
    simp only [ite_true,lt_self_iff_false,if_false,add_zero,hx i,map_smul,smul_smul]
  · rw [hk j i hij,map_zero,if_neg hij.ne',if_neg hij.not_gt,add_zero]

theorem quadratic_highest : L.quadratic x = casimirValue δ • x := by
  simp only [quadratic_apply,quadratic_highest_term h hx hk,sum_add_distrib,sum_ite_eq,
    if_true,mem_univ,casimirValue,add_smul,sum_smul,ite_smul,zero_smul]

omit h hx hk in
theorem Simple.quadratic (hl : L.Simple δ) (v : L.V) :
    L.quadratic v = casimirValue δ • v := by
  let S := ker (L.quadratic - casimirValue δ • (1 : Module.End ℂ L.V))
  have he (u : L.V) : u ∈ S ↔ L.quadratic u = casimirValue δ • u := by
    simp only [S,mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero]
  have hs : L.Stable S := by
    intro i j u hu
    rw [he,← hl.rational.commute_quadratic,(he u).mp hu,map_smul]
  obtain ⟨y,hy,hn,hk⟩ := hl.highest
  exact (he v).mp (hl.mem_stable hs hn ((he y).mpr (quadratic_highest hl.rational hy hk)) v)

end Space
end Upq.Angular
