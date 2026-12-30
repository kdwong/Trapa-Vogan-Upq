import Upq.SecondLowering

/-! # Each marked Casimir is one row of the two-column operator -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct InnerProductSpace
namespace Upq.Interlacing
variable {E : Type} [AddCommGroup E] [Module ℂ E]
    (p : Interlacing (Module.End ℂ E)) (z : E)

theorem first_K_left : first (p.K (colL z)) = p.A z + z := by
  simp [K_apply,add_comm]
theorem first_K_right : first (p.K (colR z)) = p.A z := by simp [K_apply]
theorem last_K_left : last (p.K (colL z)) = p.B z := by simp [K_apply]
theorem last_K_right : last (p.K (colR z)) = p.B z + z := by
  simp [K_apply,add_comm]

end Upq.Interlacing
namespace Upq.Angular.JointFace
open Interlacing
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {c : ℤ} {A : Order n} {x : Row} {m : Fin (n+1)}
    (F : JointFace S L N M c)

theorem Φ_part_left (z : Double (S.Z A L N)) (i) :
    F.Φ A (S.parts A L N (S.left i) z) =
      F.lowerL A (onLeft ((S.R A).coeff N) ((S.L A).coord L i) (first z)) := by
  rw [Φ_apply,Sides.parts,Sides.both,Sides.first_left,Sides.last_left,map_zero,add_zero]

theorem Φ_part_right (z : Double (S.Z A L N)) (k) :
    F.Φ A (S.parts A L N (S.right k) z) =
      F.lowerR A (onRight ((S.L A).coeff L) ((S.R A).coord N k) (last z)) := by
  rw [Φ_apply,Sides.parts,Sides.both,Sides.first_right,Sides.last_right,map_zero,zero_add]

variable (hm : M.Rational) (hl : L.Rational) (hn : N.Rational)
include hm

theorem casimir_left (i) (z : Double (S.Z A L N)) :
    M.E S.mark (S.l i) (M.E (S.l i) S.mark (F.Φ A z)) =
    F.Φ A (S.parts A L N (S.left i) ((S.factors A hl hn c).K z)) := by
  rw [Φ_part_left]
  induction z using double_induction (V := (S.L A).coeff L) (W := (S.R A).coeff N) with
  | hz => simp
  | ha u v hu hv => simp only [map_add,hu,hv]
  | hl p q =>
    rw [Φ_left,F.left_twoL hm,first_K_left,A_pure,← TensorProduct.add_tmul,onLeft_apply,
      Φ_one_left]
    rfl
  | hr p q =>
    rw [Φ_right,F.left_twoR hm,first_K_right,A_pure,onLeft_apply,Φ_one_left]
    rfl

theorem casimir_right (k) (z : Double (S.Z A L N)) :
    M.E (S.r k) S.mark (M.E S.mark (S.r k) (F.Φ A z)) =
    F.Φ A (S.parts A L N (S.right k) ((S.factors A hl hn c).K z)) := by
  rw [Φ_part_right]
  induction z using double_induction (V := (S.L A).coeff L) (W := (S.R A).coeff N) with
  | hz => simp
  | ha u v hu hv => simp only [map_add,hu,hv]
  | hl p q =>
    rw [Φ_left,F.right_twoL hm,last_K_left,B_pure,onRight_apply,Φ_one_right]
    rfl
  | hr p q =>
    rw [Φ_right,F.right_twoR hm,last_K_right,B_pure,← TensorProduct.tmul_add,onRight_apply,
      Φ_one_right]
    rfl

end Upq.Angular.JointFace
