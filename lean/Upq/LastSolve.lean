import Upq.LastContraction
import Upq.SymmetricNull
import Upq.Eliminate

/-! # Solvability of the last-row equations on symmetric tensors -/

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

include ha hl hp ht hq hm hh hv hf

theorem last_solve {s : ℝ} (hs : 0 < s)
    (hr : r ∈ L.symWeight d A.γ) (hw : q ∈ L.contragredient.symWeight (d+1) A.γ) :
    ∃ p ∈ L.symWeight d A.γ, ∃ y ∈ L.contragredient.symWeight (d+1) A.γ,
      (x.heightAt n d a:ℂ) • ((x.widthAt a:ℂ) • p) +
        A.contracted L d (x.v+1) y + (s:ℂ) • p = r ∧
      A.H (L.carried (d+1)) (A.fused L.contragredient (x.v+1:ℤ) 1 (d+1)
        ((x.widthAt a:ℂ) • L.symCup d p + L.symCup d (L.excessColumn d b (x.widthAt a) y) +
          A.carriedQ L (d+1) a y + (s:ℂ) • y - q)) = 0 := by
  have hh' := x.height_pos d hh
  have hv' : 0 < x.widthAt a := by rw [Row.widthAt]; exact_mod_cast hv
  have ht' : 0 < (n:ℤ)+a+(x.v+1)-1 := by omega
  refine Hermitian.eliminate
    (B := A.H (L.carried (d+1)) * A.fused L.contragredient (x.v+1:ℤ) 1 (d+1))
    (R := A.carriedQ L (d+1) a) (U := deficit L (d+1) (x.heightAt n d a))
    (Y := L.symCup d) (G := A.contracted L d (x.v+1)) (C := L.removePair d)
    (D := L.excessColumn d b (x.widthAt a))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hh' hv' hs hr hw
  · exact fun _ he ↦ lemma74 ha hl.contragredient hp ht (Or.inl rfl) he.1 he.2
  · exact fun _ he ↦ fused_null ha hl.contragredient hp ht he
  · exact fun _ he ↦ deficit_mem (carried_mem hl he a) _
  · exact fun _ he ↦ symCup_mem ha hl hp ht he
  · exact fun _ he ↦ contracted_mem hl he _
  · exact fun _ he ↦ mixed_estimate hl ha hp ht hq hm ht' he
  · exact fun _ he ↦ contracted_estimate ha hl hp ht he
  · exact fun _ he ↦ last_contraction hl hf a he
  · intro y he
    rw [deficit_apply,L.insert_remove (carried_mem hl he a).2]

end Order
end Upq.Angular
