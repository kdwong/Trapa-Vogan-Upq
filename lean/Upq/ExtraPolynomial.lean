import Upq.PeelPosition
import Upq.PolynomialDifference

/-! # The lower endpoint polynomial in the representation with one extra factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order

def extendedP (A : Order n) (L : Space n) (v b : ℤ) (d : ℕ) :
    Module.End ℂ (L.power (d+1)).V :=
  A.P (L.power d) v + (L.power d).K (b+d) * L.transferSum d

theorem extended_apply (A : Order n) (L : Space n) (v b : ℤ) (w : (L.power (d+1)).V) :
    A.extendedP L v b d w =
      A.P (L.power d) v w + (L.power d).K (b+d) (L.transferSum d w) := rfl

theorem extended_shift (A : Order n) (L : Space n) (x : Row) (w : (L.power (d+1)).V) :
    A.extendedP L x.v (2*x.v) d w + (x.diameter:ℂ) • L.transferSum d w =
      A.extendedP L x.v x.γ d w := by
  rw [extended_apply,extended_apply,K_apply,K_apply,Row.diameter,Row.γ]
  push_cast
  module

theorem translated_difference (v : ℤ) {w : (L.power (d+1)).V}
    (hw : w ∈ (L.power (d+1)).weight A.γ) :
    (d+1:ℂ)⁻¹ • (A.P (L.power d) (((v+1:ℤ):ℝ)+d) w - A.P (L.power d) v w) =
      (L.power d).K (2*v+d) w := by
  rw [A.difference hw]
  have he : (((v+1:ℤ):ℝ)+d-(v:ℝ)) = d+1 := by push_cast; ring
  rw [he,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,
    inv_smul_smul₀ (Fusion.rank_ne d),slope_apply,K_apply]
  push_cast
  module

theorem extra_regular (A : Order n) (hl : L.Rational) (a : ℤ) (t : ℝ)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Function.Injective (A.family (d := d) hl a 1 0 (-t)) := by
  intro u v he
  apply Subtype.ext
  apply A.position_injective L 0 ((a:ℝ) + -1*(t+↑(0:ℕ)))
    (fun _ ↦ lattice_gap _ _ ht (Or.inr rfl) 0) (fun _ ↦ lattice_gap _ _ ht (Or.inr rfl) 0)
  have hh := congrArg Subtype.val he
  rw [family_val,family_val,one_mul] at hh
  rw [Nat.cast_zero,add_zero,neg_one_mul]
  exact hh

end Order
end Upq.Angular
