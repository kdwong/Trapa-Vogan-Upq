import Upq.ExchangeSum
import Upq.WeightSpectrum

/-! # The normalized scalar on each compact root string -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open scoped InnerProductSpace
variable {n : ℕ} {L : Space n} {i j : Fin n} {γ : Weight n} {l : ℕ} {x : L.V}

private theorem powers (h : L.Rational) (hn : i ≠ j) (hd : γ j ≤ γ i)
    (hx : L.String γ i j l x) (k : ℕ) :
    (L.E j i ^ k) ((L.E i j ^ k) x) = (stringFactor (Space.diff γ i j) l k : ℂ) • x := by
  have he := hx.2
  rw [h.casimir_of_le hd,End.mul_apply] at he
  have hd' : (Space.diff γ i j : ℂ) = (γ i : ℂ) - γ j := by
    rw [← Int.cast_sub,← Int.natAbs_of_nonneg (sub_nonneg.mpr hd),Int.cast_natCast]
    rfl
  induction k with
  | zero => simp [stringFactor]
  | succ k ih =>
    rw [pow_succ,pow_succ' (L.E i j),End.mul_apply,End.mul_apply,
      h.eigen_power hn hx.1 he k,map_smul,ih,smul_smul,stringFactor_step]
    push_cast
    rw [hd']

private theorem move (h : L.Rational) (i j : Fin n) (k : ℕ) (v w : L.V) :
    ⟪v,(L.E i j ^ k) w⟫_ℂ = ⟪(L.E j i ^ k) v,w⟫_ℂ := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ (L.E j i),End.mul_apply,End.mul_apply,← h.hermitian j i,ih]

private theorem pow_map {W : Type} [AddCommGroup W] [Module ℂ W]
    {S : W →ₗ[ℂ] V} {A : End ℂ V} {B : End ℂ W} (h : ∀ v, A (S v) = S (B v))
    (k : ℕ) (v : W) : (A ^ k) (S v) = S ((B ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ' B,End.mul_apply,End.mul_apply,ih,h]

namespace Pair
variable (P : Pair V)

theorem opposite_power {R : End ℂ V} (hc : Commute P.F R) (he : ∀ v, P.f (R v) = P.f (P.F v))
    (k : ℕ) (v : V) : P.f ((P.F ^ k) v) = P.f ((R ^ k) v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ R,End.mul_apply,End.mul_apply,← he,← End.mul_apply,
      (hc.pow_left k).eq.symm,End.mul_apply,ih]

theorem evaluate {t : ℝ} (ht : 0 ≤ t) (h : L.Rational) (hn : i ≠ j) (hd : γ j ≤ γ i)
    (hx : L.String γ i j l x) (hr : P.r = t + Space.diff γ i j / 2 + 1)
    {R : End ℂ V} (hc : Commute P.F R) (he : ∀ v, P.f (R v) = P.f (P.F v))
    {S : L.V →ₗ[ℂ] V} (hu : ∀ v, P.K (S v) = S (L.E i j v))
    (hw : ∀ v, R (S v) = S (L.E j i v)) (hf : ∀ v, P.f (S v) = ⟪x,v⟫_ℂ)
    (v : L.V) : P.series 0 (S v) = (scalar (Space.diff γ i j) l t : ℂ) * P.f (S v) := by
  let d := Space.diff γ i j
  have term (k : ℕ) : P.coeff (0+k) ((P.K ^ k) (S v)) =
      ((factor P.r k * stringFactor d l k : ℝ) : ℂ) * P.f (S v) := by
    rw [zero_add,coeff,LinearMap.smul_apply,LinearMap.comp_apply,
      P.opposite_power hc he,pow_map hu,pow_map hw,hf,hf,move h,move h,powers h hn hd hx,
      inner_smul_left,Complex.conj_ofReal,smul_eq_mul,Complex.ofReal_mul,mul_assoc]
  change P.value 0 (S v) = _
  unfold value
  simp_rw [term]
  rw [finsum_eq_sum_of_support_subset _ (s := range (l+1)) ?_,← sum_mul,← Complex.ofReal_sum,
    hr,normalized d l t ht]
  intro k hk
  apply mem_range.mpr
  by_contra! hle
  exact hk (by simp [stringFactor_zero d l k (by omega)])

end Pair
end Transposition
end Upq.Angular
end
