import Upq.ExchangeIntegral

/-! # A locally finite series for the adjacent intertwiner -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The raising operator K is compact. E and F are the positive
and negative root operators for one of the two complex factors.
The inducing functional has coroot value r in that factor. -/
structure Pair (V : Type) [AddCommGroup V] [Module ℂ V] where
  K : End ℂ V
  E : End ℂ V
  F : End ℂ V
  H : End ℂ V
  f : V →ₗ[ℂ] ℂ
  r : ℝ
  pos : 0 < r
  finite : ∀ v, ∃ n : ℕ, (K ^ n) v = 0
  ef : ∀ v, E (F v) - F (E v) = H v
  hf : ∀ v, H (F v) - F (H v) = (-2 : ℂ) • F v
  kf : ∀ v, K (F v) - F (K v) = H v
  kh : ∀ v, K (H v) - H (K v) = (-2 : ℂ) • E v
  ke : ∀ v, K (E v) = E (K v)
  high : ∀ v, f (E v) = 0
  weight : ∀ v, f (H v) = (r : ℂ) * f v

def factor (r : ℝ) (k : ℕ) : ℝ := (-1)^k / (k.factorial * rising r k)

theorem factor_step {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (-(k+1 : ℂ) * ((r : ℂ) + k)) * factor r (k+1) = factor r k := by
  have hn := (rising_pos hr k).ne'
  have hp : 0 < r+k := by positivity
  have h : (-(k+1 : ℝ) * (r+k)) * factor r (k+1) = factor r k := by
    rw [factor,factor,Nat.factorial_succ,pow_succ,
      show rising r (k+1) = rising r k * (r+k) from prod_range_succ _ _]
    push_cast
    field_simp
  exact_mod_cast h

theorem pow_zero_of_le {K : End ℂ V} {n m : ℕ} {v : V} (h : (K ^ n) v = 0)
    (hn : n ≤ m) : (K ^ m) v = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,End.mul_apply,h,map_zero]

namespace Pair
variable (P : Pair V)

def coeff (s : ℕ) : V →ₗ[ℂ] ℂ :=
  (factor P.r s : ℂ) • P.f.comp (P.F ^ s)

def value (s : ℕ) (v : V) : ℂ :=
  ∑ᶠ k : ℕ, P.coeff (s+k) ((P.K ^ k) v)

theorem truncate (s : ℕ) {n : ℕ} {v : V} (h : (P.K ^ n) v = 0) :
    P.value s v = ∑ k ∈ range n, P.coeff (s+k) ((P.K ^ k) v) := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! he
  exact hk (by dsimp only; rw [pow_zero_of_le h he,map_zero])

def series (s : ℕ) : V →ₗ[ℂ] ℂ where
  toFun := P.value s
  map_add' := by
    intro x y
    obtain ⟨m,hm⟩ := P.finite x
    obtain ⟨n,hn⟩ := P.finite y
    have hx := pow_zero_of_le hm (le_max_left m n)
    have hy := pow_zero_of_le hn (le_max_right m n)
    rw [P.truncate _ (show (P.K ^ max m n) (x+y) = 0 by rw [map_add,hx,hy,zero_add]),
      P.truncate _ hx,P.truncate _ hy]
    simp only [map_add,sum_add_distrib]
  map_smul' := by
    intro c x
    obtain ⟨n,hn⟩ := P.finite x
    rw [P.truncate _ (show (P.K ^ n) (c • x) = 0 by rw [map_smul,hn,smul_zero]),
      P.truncate _ hn,RingHom.id_apply]
    simp only [map_smul,smul_sum]

theorem step (s : ℕ) (v : V) :
    P.series s v = P.coeff s v + P.series (s+1) (P.K v) := by
  obtain ⟨n,hn⟩ := P.finite (P.K v)
  have he : (P.K ^ (n+1)) v = 0 := by rw [pow_succ,End.mul_apply,hn]
  change P.value _ _ = _ + P.value _ _
  rw [P.truncate _ he,P.truncate _ hn,sum_range_succ',add_comm]
  simp only [Nat.add_zero,pow_zero,End.one_apply,Nat.add_right_comm s 1,← Nat.add_assoc,
    pow_succ,End.mul_apply]

end Pair
end Transposition
end Upq.Angular
end
