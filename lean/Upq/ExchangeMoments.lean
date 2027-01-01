import Upq.ExchangeValue
import Upq.ExchangeScalar

/-! # Compact root strings detected by a weight functional -/

noncomputable section
open Finset Module
namespace Upq.Angular.Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {E F H : End ℂ V} {f : V →ₗ[ℂ] ℂ} {d : ℕ}

/-- A compact root pair with an eigenfunctional of nonnegative weight. -/
structure RootPair (E F H : End ℂ V) (f : V →ₗ[ℂ] ℂ) (d : ℕ) : Prop where
  ef : ∀ v, E (F v) - F (E v) = H v
  eh : ∀ v, E (H v) - H (E v) = (-2:ℂ) • E v
  fh : ∀ v, F (H v) - H (F v) = (2:ℂ) • F v
  weight : ∀ v, f (H v) = (d:ℂ) * f v

def moment (E F : End ℂ V) (f : V →ₗ[ℂ] ℂ) (n : ℕ) : V →ₗ[ℂ] ℂ :=
  f.comp ((F^n) * (E^n))

namespace RootPair
variable (h : RootPair E F H f d)
include h

private theorem power_E (n : ℕ) (v : V) :
    (E^n) (F (E v)) = F ((E^(n+1)) v) +
      (n:ℂ) • H ((E^n) v) - (n*((n:ℂ)-1)) • (E^n) v := by
  induction n with
  | zero => simp
  | succ k ih =>
    have a := h.ef ((E^(k+1)) v)
    have b := h.eh ((E^k) v)
    rw [pow_succ' E (k+1),pow_succ',End.mul_apply,ih]
    rw [pow_succ' E k] at a ⊢
    simp only [End.mul_apply] at a
    simp only [map_add,map_sub,map_smul,End.mul_apply,Nat.cast_succ,
      sub_eq_iff_eq_add.mp a,sub_eq_iff_eq_add.mp b]
    module

private theorem weight_F (n : ℕ) (v : V) :
    f ((F^n) (H v)) = ((d:ℂ)+2*n) * f ((F^n) v) := by
  induction n generalizing v with
  | zero => simp [h.weight]
  | succ k ih =>
    rw [pow_succ,End.mul_apply,End.mul_apply,sub_eq_iff_eq_add.mp (h.fh v),
      map_add,map_smul,map_add,map_smul,smul_eq_mul,ih,Nat.cast_succ]
    ring

theorem recurrence (n : ℕ) (v : V) :
    moment E F f n (F (E v)) =
      moment E F f (n+1) v + (level d n : ℂ) * moment E F f n v := by
  simp only [moment,LinearMap.comp_apply,End.mul_apply,h.power_E n v,
    map_add,map_sub,map_smul,smul_eq_mul,h.weight_F,pow_succ F n,level]
  push_cast
  ring

end RootPair
end Upq.Angular.Transposition
end
