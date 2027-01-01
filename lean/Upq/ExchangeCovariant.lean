import Upq.ExchangeSeries

/-! # Covariance under the two exchanged root spaces -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

namespace Pair
variable (P : Pair V)

theorem descent {Q : ℕ → V → Prop} (hz : ∀ s, Q s 0)
    (hs : ∀ s v, Q (s+1) (P.K v) → Q s v) (s : ℕ) (v : V) : Q s v := by
  obtain ⟨n,hn⟩ := P.finite v
  induction n generalizing s v with
  | zero => simp only [pow_zero,End.one_apply] at hn; rw [hn]; exact hz _
  | succ n ih =>
    rw [pow_succ,End.mul_apply] at hn
    exact hs _ _ (ih _ _ hn)

theorem shift {D : End ℂ V} {a δ : ℂ} (hf : ∀ v, P.f (D v) = δ * P.f v)
    (hd : ∀ v, P.F (D v) = D (P.F v) + a • P.F v) (s : ℕ) (v : V) :
    P.f ((P.F ^ s) (D v)) = (δ+a*s) * P.f ((P.F ^ s) v) := by
  induction s generalizing v with
  | zero => simp [hf]
  | succ s ih =>
    rw [pow_succ,End.mul_apply,End.mul_apply,hd,map_add,map_add,ih,map_smul,map_smul,smul_eq_mul]
    push_cast
    ring

theorem exponent (s : ℕ) (v : V) :
    P.f ((P.F ^ s) (P.H v)) = ((P.r : ℂ)+2*s) * P.f ((P.F ^ s) v) := by
  apply P.shift P.weight
  intro x
  rw [sub_eq_iff_eq_add.mp (P.hf x)]
  module

private theorem lower (s : ℕ) (v : V) :
    P.f ((P.F ^ (s+1)) (P.E v)) =
    (-(s+1 : ℂ) * (P.r+s)) * P.f ((P.F ^ s) v) := by
  induction s generalizing v with
  | zero =>
    have h := congrArg P.f (P.ef v)
    rw [map_sub,P.high,P.weight] at h
    simp only [Nat.zero_add,pow_one,pow_zero,End.one_apply,Nat.cast_zero]
    linear_combination -h
  | succ s ih =>
    have he : P.F (P.E v) = P.E (P.F v) - P.H v := by rw [sub_eq_iff_eq_add.mp (P.ef v)]; abel
    rw [pow_succ P.F (s+1),End.mul_apply,he,map_sub,map_sub,ih,P.exponent,pow_succ,End.mul_apply]
    push_cast
    ring

theorem coeff_E (s : ℕ) (v : V) : P.coeff (s+1) (P.E v) = P.coeff s v := by
  simp only [coeff,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,P.lower]
  rw [← mul_assoc,mul_comm _ (-(s+1:ℂ) * _),factor_step P.pos]

theorem coeff_F (s : ℕ) (v : V) :
    P.coeff s (P.F v) = (-(s+1:ℂ) * (P.r+s)) * P.coeff (s+1) v := by
  simp only [coeff,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,pow_succ,End.mul_apply]
  rw [← mul_assoc,factor_step P.pos]

theorem series_E (s : ℕ) (v : V) : P.series (s+1) (P.E v) = P.series s v := by
  refine P.descent (Q := fun s v ↦ P.series (s+1) (P.E v) = P.series s v)
    (fun _ ↦ by simp) ?_ s v
  intro k x ih
  rw [P.step (k+1),P.ke,P.coeff_E,ih,← P.step]

theorem second (v : V) : P.series 0 (P.K v - P.E v) = 0 := by
  rw [map_sub,P.step 0 (P.E v),P.ke,P.series_E]
  simp [coeff,factor,P.high]

theorem diagonal {D : End ℂ V} {a b δ : ℂ} (hf : ∀ v, P.f (D v) = δ * P.f v)
    (hd : ∀ v, P.F (D v) = D (P.F v) + a • P.F v)
    (hk : ∀ v, P.K (D v) = D (P.K v) - (a-b) • P.E v - b • P.K v)
    (s : ℕ) (v : V) : P.series s (D v) = (δ+a*s-a+b) * P.series s v := by
  refine P.descent (Q := fun k x ↦ P.series k (D x) = (δ+a*k-a+b) * P.series k x)
    (fun _ ↦ by simp) ?_ s v
  intro k x ih
  have he : P.coeff k (D x) = (δ+a*k) * P.coeff k x := by
    simp only [coeff,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,P.shift hf hd]
    ring
  rw [P.step k (D x),he,hk,map_sub,map_sub,ih,map_smul,map_smul,P.series_E,
    smul_eq_mul,smul_eq_mul,P.step k x]
  push_cast
  ring

theorem series_H (s : ℕ) (v : V) :
    P.series s (P.H v) = ((P.r:ℂ) + 2*s - 2 + 0) * P.series s v := by
  refine P.diagonal P.weight ?_ ?_ s v
  · intro x
    rw [sub_eq_iff_eq_add.mp (P.hf x)]
    module
  intro x
  rw [sub_eq_iff_eq_add.mp (P.kh x)]
  module

theorem series_F (s : ℕ) (v : V) :
    P.series s (P.F v) = - (s:ℂ) * (P.r+s-1) * P.series (s+1) v := by
  refine P.descent (Q := fun k x ↦ P.series k (P.F x) =
    - (k:ℂ) * (P.r+k-1) * P.series (k+1) x) (fun _ ↦ by simp) ?_ s v
  intro k x ih
  rw [P.step k (P.F x),P.coeff_F,sub_eq_iff_eq_add.mp (P.kf x),map_add,ih,P.series_H,
    P.step (k+1) x]
  push_cast
  ring

theorem first (v : V) : P.series 0 (P.F v) = 0 := by simp [P.series_F]

end Pair
end Transposition
end Upq.Angular
end
