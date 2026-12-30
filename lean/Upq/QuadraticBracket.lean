import Upq.ContractionTerms

/-! # The commutator of the two contractions -/

noncomputable section
open Finset
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}
open Contractions

theorem CB_eq (E : Compact.Action p n V) (i j : Fin n) :
    CB E i j = ∑ a, term E i j a := rfl

theorem CB_bracket (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
    (i j k l : Fin n) :
    commutator (CB E i j) (CB E k l) v =
      (p : ℂ) • ((if j = k then CB E i l v else 0) - (if i = l then CB E k j v else 0)) +
      (CB E k j (Axes.D E i l v) - Axes.D E k j (CB E i l v)) := by
  rw [CB_eq,CB_eq,map_sum commutator,LinearMap.sum_apply,LinearMap.sum_apply]
  simp only [map_sum,LinearMap.sum_apply,cross h hv,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
    sum_ite_irrel,CB_eq,Nat.cast_smul_eq_nsmul,smul_sub,← Finset.smul_sum]
  split_ifs <;> simp

end Upq
