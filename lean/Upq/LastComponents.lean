import Upq.LastSolve

/-! # The two components in the symmetric tensor presentation -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
variable (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (ht : Opposition.polynomial D (x.v+1)) (hq : Opposition.polynomial (dual D) a)
    (hm : A.mixedSign (L.power d) (x.v+1:ℤ) a)
    (hh : 0 < (n:ℤ)+a+x.v) (hv : 0 < a+x.u) (hf : b = x.γ + ↑(d+1:ℕ))
    {r : (L.power d).V} {q : (L.carried (d+1)).V}

def firstColumn (A : Order n) (L : Space n) (x : Row) (a : ℤ) (d : ℕ)
    (p : (L.power d).V) (w : (L.carried (d+1)).V) : (L.power d).V :=
  (x.heightAt n d a:ℂ) • ((x.widthAt a:ℂ) • p) + A.contracted L d (x.v+1) w

def secondColumn (A : Order n) (L : Space n) (x : Row) (a b : ℤ) (d : ℕ)
    (p : (L.power d).V) (w : (L.carried (d+1)).V) : (L.carried (d+1)).V :=
  (x.widthAt a:ℂ) • L.symCup d p + L.symCup d (L.excessColumn d b (x.widthAt a) w) +
    A.carriedQ L (d+1) a w

include hl hf hh
theorem excess_mem (hw : q ∈ L.contragredient.symWeight (d+1) A.γ) :
    L.excessColumn d b (x.widthAt a) q ∈ L.symWeight d A.γ := by
  have he : (x.heightAt n d a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (x.height_pos d hh).ne'
  apply (Submodule.smul_mem_iff _ he).mp
  rw [eq_sub_iff_add_eq.mpr (last_contraction hl hf a hw).symm]
  exact Submodule.sub_mem _ (contracted_mem hl hw _) (L.remove_mem (carried_mem hl hw a))

include ha hp ht in
theorem secondColumn_mem (hr : r ∈ L.symWeight d A.γ)
    (hw : q ∈ L.contragredient.symWeight (d+1) A.γ) :
    A.secondColumn L x a b d r q ∈ L.contragredient.symWeight (d+1) A.γ :=
  Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (symCup_mem ha hl hp ht hr))
    (symCup_mem ha hl hp ht (excess_mem hl hh hf hw))) (carried_mem hl hw a)

omit hh in
theorem column_difference (hw : q ∈ L.contragredient.symWeight (d+1) A.γ)
    (a : ℤ) (p : (L.power d).V) :
    A.firstColumn L x a d p q - L.removePair d (A.secondColumn L x a b d p q) =
    ((a:ℂ)+x.v) • ((x.widthAt a:ℂ) • p + L.excessColumn d b (x.widthAt a) q) := by
  rw [firstColumn,secondColumn,map_add,map_add,map_smul,remove_insert,remove_insert,
    last_contraction hl hf a hw,Row.height_cast]
  module

end Order
end Upq.Angular
