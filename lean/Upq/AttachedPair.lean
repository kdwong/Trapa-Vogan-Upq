import Upq.CarriedSwap
import Upq.Attached
import Upq.MixedMetric

/-! # Identification of each modified polynomial with the mixed form -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
open Hermitian.Fusion
variable (hl : L.Rational) (i : Fin (d+1))

abbrev joined (A : Order n) (hl : L.Rational) (a b : ℤ) (i : Fin (d+1)) (s : ℝ) :=
  A.carriedMetric hl (d+1) a *
    attached (L.links A.γ) (A.family hl.contragredient b 1) ((n:ℤ)+a+b-1 : ℤ) i s

theorem carriedMetric_val (A : Order n) (p : (L.carried d).weight A.γ) (z : ℝ) :
    (A.carriedMetric hl d z p).val = A.H (L.carried d) (A.carriedQ L d z p.val) := rfl

theorem correction_val (p : (L.carried (d+1)).weight γ) (z : ℝ) :
    (correction (L.links γ) i z p).val = (z:ℂ) • p.val - L.link i p.val := rfl

theorem joined_value (A : Order n) (a b : ℤ) (s : ℝ) (p : (L.carried (d+1)).weight A.γ) :
    (A.joined hl a b i s p).val =
    A.H (L.carried (d+1)) (A.carriedQ L (d+1) a
      ((((n:ℝ)+a+(b+s)-1:ℝ):ℂ) • A.position L.contragredient i (b+s) p.val -
        L.link i (A.position L.contragredient i (b+s) p.val))) := by
  have he : (↑((n:ℤ)+a+b-1):ℝ) + s = (n:ℝ)+a+(b+s)-1 := by push_cast; ring
  rw [joined,attached,he,Module.End.mul_apply,carriedMetric_val,Module.End.mul_apply,
    correction_val,family_val,one_mul]

theorem joined_at (A : Order n) (a b : ℤ) (s : ℝ) (p : (L.carried (d+1)).weight A.γ) :
    atPair L i (A.joined hl a b i s p).val =
    A.H (L.power d).paired (A.mixedAction (L.power d) (b+s) a (atPair L i p.val)) := by
  rw [joined_value,atPair,comp_apply,← shuffle_H hl.contragredient,permute_Q,pair_H hl,
    pair_Q,map_sub,map_smul,link_shuffle,swap_apply_right,map_sub,map_smul,link_first]
  change A.H _ (A.QQ _ _ (_ • atPair L i (A.position _ _ _ _) - (L.power d).tracePair
    (atPair L i (A.position _ _ _ _)))) = _
  rw [atPair_P]
  rfl

end Order
end Upq.Angular
