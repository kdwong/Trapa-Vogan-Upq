import Upq.PositionRegular
import Upq.SignedSwap

/-! # Restriction of the auxiliary operators to a multiplicity space -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}
namespace Order
open Hermitian
variable (hl : L.Rational) {i j k : Fin (d+1)}

def family (A : Order n) (hl : L.Rational) (a : ℤ) (ε : ℝ) (i : Fin (d+1)) (t : ℝ) :
    Module.End ℂ ((L.power (d+1)).weight A.γ) :=
  (A.position L i (a+ε*t)).restrict (fun _ hx ↦ A.position_weight hl i _ hx)

theorem family_val (x : (L.power (d+1)).weight A.γ) (t : ℝ) :
    (A.family hl a ε i t x).val = A.position L i (a+ε*t) x.val := rfl

theorem family_continuous (A : Order n) (a : ℤ) (ε : ℝ) (i : Fin (d+1)) :
    Continuous fun p : ℝ × (L.power (d+1)).weight A.γ ↦ A.family hl a ε i p.1 p.2 := by
  have he : Continuous fun p : ℝ × (L.power (d+1)).weight A.γ ↦ (a:ℝ)+ε*p.1 :=
    continuous_const.add (continuous_const.mul continuous_fst)
  have hu : Continuous fun p : ℝ × (L.power (d+1)).weight A.γ ↦ p.2.val :=
    continuous_subtype_val.comp continuous_snd
  exact ((A.position_continuous L i).comp (he.prodMk hu)).subtype_mk
    (fun p ↦ A.position_weight hl _ _ p.2.property)

theorem family_regular (A : Order n) (a : ℤ) (he : ε = 1 ∨ ε = -1)
    (i : Fin (d+1)) (k : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Function.Injective (A.family hl a ε i (t+k)) := by
  intro x y h
  apply Subtype.ext
  apply A.position_injective L i (a+ε*(t+k))
    (fun _ ↦ lattice_gap _ _ ht he _) (fun _ ↦ lattice_gap _ _ ht he _)
  exact congrArg Subtype.val h

theorem family_action (a : ℤ) (ε t : ℝ) (x : (L.power (d+1)).weight A.γ) :
    L.signedSwap A.γ ε i j (A.family hl a ε k t x) =
    A.family hl a ε (swap i j k) t (L.signedSwap A.γ ε i j x) := by
  apply Subtype.ext
  rw [Space.signed_val,family_val,family_val,Space.signed_val,map_smul,position_shuffle]

end Order
end Upq.Angular
