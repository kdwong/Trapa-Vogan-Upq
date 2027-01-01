import Upq.ExchangeCovariant
import Upq.Tensors

/-! # Two disjoint pairs of matrix units -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ι : Type} [DecidableEq ι]

/-- In the original order a precedes b and d precedes c.
The new order interchanges both pairs. -/
structure Frame (ι : Type) where
  a : ι
  b : ι
  c : ι
  d : ι
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

namespace Frame
variable (S : Frame ι) {U : ι → ι → End ℂ V} {f : V →ₗ[ℂ] ℂ} {r : ℝ}

def up (U : ι → ι → End ℂ V) := U S.a S.b + U S.c S.d

def down (U : ι → ι → End ℂ V) := U S.b S.a + U S.d S.c

structure Highest (U : ι → ι → End ℂ V) (f : V →ₗ[ℂ] ℂ) (r : ℝ) : Prop where
  bracket : TensorPair.MatrixUnits U
  finite : ∀ v, ∃ n : ℕ, (S.up U ^ n) v = 0
  pos : 0 < r
  first : ∀ v, f (U S.a S.b v) = 0
  second : ∀ v, f (U S.d S.c v) = 0
  weight : ∀ v, f (U S.a S.a v - U S.b S.b v) = (r:ℂ) * f v

namespace Highest
variable {S} (h : S.Highest U f r)

include h in
theorem down_commutes : Commute (U S.b S.a) (S.down U) := by
  have he : Commute (U S.b S.a) (U S.d S.c) := by
    apply LinearMap.ext
    intro x
    apply sub_eq_zero.mp
    simpa only [End.mul_apply,if_neg S.ad,if_neg S.bc,sub_zero] using h.bracket S.b S.a S.d S.c x
  exact (Commute.refl _).add_right he

include h in
theorem down_eval (v : V) : f (S.down U v) = f (U S.b S.a v) := by
  rw [down,LinearMap.add_apply,map_add,h.second,add_zero]

def pair (h : S.Highest U f r) : Pair V where
  K := S.up U
  E := U S.a S.b
  F := U S.b S.a
  H := U S.a S.a - U S.b S.b
  f := f
  r := r
  pos := h.pos
  finite := h.finite
  high := h.first
  weight := h.weight
  ef := by intro v; simpa only [LinearMap.sub_apply,ite_true] using h.bracket S.a S.b S.b S.a v
  hf := by
    intro v
    have e := h.bracket S.a S.a S.b S.a v
    have g := h.bracket S.b S.b S.b S.a v
    simp only [ite_true,if_neg S.ab,if_neg S.ab.symm] at e g
    simp only [LinearMap.sub_apply,map_sub,sub_eq_iff_eq_add.mp e,sub_eq_iff_eq_add.mp g]
    module
  kf := by
    intro v
    have e := h.bracket S.a S.b S.b S.a v
    have g := h.bracket S.c S.d S.b S.a v
    simp only [ite_true,if_neg S.bd.symm,if_neg S.ac.symm] at e g
    simp only [up,LinearMap.add_apply,map_add,LinearMap.sub_apply,sub_eq_iff_eq_add.mp e,
      sub_eq_iff_eq_add.mp g]
    abel
  ke := by
    intro v
    have e := h.bracket S.c S.d S.a S.b v
    simp only [if_neg S.ad.symm,if_neg S.bc.symm,sub_zero,sub_eq_zero] at e
    simp only [up,LinearMap.add_apply,map_add,e]
  kh := by
    intro v
    have e := h.bracket S.a S.b S.a S.a v
    have g := h.bracket S.a S.b S.b S.b v
    have k := h.bracket S.c S.d S.a S.a v
    have l := h.bracket S.c S.d S.b S.b v
    simp only [if_neg S.ab,if_neg S.ab.symm,if_neg S.ad.symm,if_neg S.ac.symm,
      if_neg S.bd.symm,if_neg S.bc.symm,ite_true] at e g k l
    simp only [up,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub,
      sub_eq_iff_eq_add.mp e,sub_eq_iff_eq_add.mp g,sub_eq_iff_eq_add.mp k,sub_eq_iff_eq_add.mp l]
    module

end Highest
end Frame
end Transposition
end Upq.Angular
end
