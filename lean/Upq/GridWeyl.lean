import Upq.GridGraph

/-! # The two signed generators of the Weyl algebra -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

def creator (i : Index p q) (j : Index r s) : Module.End ℂ (Poly p q r s) :=
  if sign i = sign j then LinearMap.mulLeft ℂ (X (i,j)) else -(pderiv (i,j)).toLinearMap

def annihilator (i : Index p q) (j : Index r s) : Module.End ℂ (Poly p q r s) :=
  if sign i = sign j then (pderiv (i,j)).toLinearMap else -LinearMap.mulLeft ℂ (X (i,j) : Poly p q r s)

variable (H : Sesqui (Poly p q r s)) (j : Index r s) (u v : Poly p q r s)

/-- The intertwining equations of the Weyl algebra in the two variables
of a sesquilinear form. -/
structure Covariant (g : RealGroup p q) (H : Sesqui (Poly p q r s)) : Prop where
  first : ∀ (j : Index r s) u v (i : Index p q),
    H (creator i j u) v = ∑ k, conj (parts g k i) * H u (annihilator k j v)
  second : ∀ (j : Index r s) u v (i : Index p q),
    H (annihilator i j u) v = ∑ k, parts g k i * H u (creator k j v)

theorem left_creator (i : Index p q) :
    H (creator i j u) v = if sign j = 1 then difference (xa H j u v) (db H j u v) i
      else -difference (da H j u v) (xb H j u v) i := by
  cases i <;> cases j <;> norm_num [creator,sign,difference,xa,db,da,xb,raised,lowered,
    exchange,Function.Involutive.toPerm,switch]

theorem left_annihilator (i : Index p q) :
    H (annihilator i j u) v = if sign j = 1 then difference (da H j u v) (xb H j u v) i
      else -difference (xa H j u v) (db H j u v) i := by
  cases i <;> cases j <;> norm_num [annihilator,sign,difference,xa,db,da,xb,raised,lowered,
    exchange,Function.Involutive.toPerm,switch]

theorem right_creator (i : Index p q) :
    H u (creator i j v) = if sign j = 1 then difference (xb H j u v) (da H j u v) i
      else -difference (db H j u v) (xa H j u v) i := by
  cases i <;> cases j <;> norm_num [creator,sign,difference,xa,db,da,xb,raised,lowered,
    exchange,Function.Involutive.toPerm,switch]

theorem right_annihilator (i : Index p q) :
    H u (annihilator i j v) = if sign j = 1 then difference (db H j u v) (xa H j u v) i
      else -difference (xb H j u v) (da H j u v) i := by
  cases i <;> cases j <;> norm_num [annihilator,sign,difference,xa,db,da,xb,raised,lowered,
    exchange,Function.Involutive.toPerm,switch]

theorem covariant (a b : ℤ) (g : RealGroup p q) :
    Covariant g (form (r := r) (s := s) a b g) := by
  constructor <;> intro j u v i
  · have ha := congrFun ((graph_iff _ _ _ _).mp (equation_a j u v a b g)) i
    have hb := congrFun ((graph_iff _ _ _ _).mp (equation_b j u v a b g)) i
    by_cases h : sign j = 1
    · simpa only [left_creator,right_annihilator,if_pos h,pull,twist,RingHom.comp_apply,
        RingHom.id_apply] using ha
    · simp only [left_creator,right_annihilator,if_neg h,mul_neg,sum_neg_distrib]
      simpa only [pull,twist,if_neg h,neg_inj] using hb
  · have ha := congrFun ((graph_iff _ _ _ _).mp (equation_a j u v a b g)) i
    have hb := congrFun ((graph_iff _ _ _ _).mp (equation_b j u v a b g)) i
    by_cases h : sign j = 1
    · simpa only [left_annihilator,right_creator,if_pos h,pull,twist,RingHom.id_apply] using hb
    · simp only [left_annihilator,right_creator,if_neg h,mul_neg,sum_neg_distrib]
      simpa only [pull,twist,if_neg h,neg_inj,RingHom.comp_apply,starRingEnd_self_apply] using ha

end Upq.Oscillator.Grid
end
