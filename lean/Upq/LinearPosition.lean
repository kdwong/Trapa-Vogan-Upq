import Upq.Lines
import Upq.OrientedPolynomial

/-! # Recovering the linear factors from displaced quadratic polynomials -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

variable (A : Order n)

theorem position_factors (L : Space n) (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    A.position L i z x =
      A.line L A.upperEnd i z (A.reverse.line L A.lowerEnd i z x) := by
  rw [position_apply,line_apply,line_apply,L.shuffle_product,swap_mul_self,L.shuffle_one,
    reverse_down,down_eq,up_eq]
  rfl

def spread (r : ℕ) := A.displaced A.upperEnd A.lowerEnd r

theorem spread_wide (r : ℕ) : Wide A.upperEnd A.lowerEnd r := by
  intro i
  unfold upperEnd lowerEnd
  have := (A.row i).valid
  omega

@[simp] theorem spread_γ (r : ℕ) : (A.spread r).γ = A.γ := by
  rw [spread,displaced_γ _ (A.spread_wide r)]
  rfl

theorem spread_presents (ha : A.Presents D) (r : ℕ) :
    (A.spread r).Presents (A.spread r).rows := by
  refine ⟨rfl,by rw [spread_γ]; exact ha.2.1,?_⟩
  intro i j hij
  simp only [Function.comp_apply,spread,displaced_radius _ (A.spread_wide r)]
  exact add_le_add_left (ha.2.2 hij) _

theorem spread_plus (L : Space n) (r : ℕ) (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    (A.spread r).position L i (z+r) x =
      A.position L i z x + ((2:ℂ)*r) • A.line L A.upperEnd i z x := by
  rw [position_apply,position_apply,line_apply,spread,P,Module.End.mul_apply,
    A.displaced_T (A.spread_wide r),A.displaced_U (A.spread_wide r),P,
    Module.End.mul_apply,← down_eq,← up_eq,← reverse_down,← reverse_down,
    down_linear,down_linear]
  simp only [Int.cast_natCast,Complex.ofReal_natCast,map_smul,map_add,map_sub]
  module

theorem spread_minus (L : Space n) (r : ℕ) (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    (A.spread r).position L i (z-r) x =
      A.position L i z x - ((2:ℂ)*r) • A.reverse.line L A.lowerEnd i z x := by
  rw [position_apply,position_apply,line_apply,spread,P,Module.End.mul_apply,
    A.displaced_T (A.spread_wide r),A.displaced_U (A.spread_wide r),P,
    Module.End.mul_apply,← down_eq,← up_eq,← reverse_down,← reverse_down,sub_eq_add_neg z (↑r:ℝ),
    down_linear,down_linear]
  simp only [Int.cast_natCast,Complex.ofReal_natCast,Complex.ofReal_neg,map_smul,map_add,map_sub]
  module

end Order
end Upq.Angular
