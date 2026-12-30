import Upq.LastParameters

/-! # The contraction identity without a limiting argument -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

theorem pair_P (A : Order n) (z : ℝ) (q : (L.carried (d+1)).V) :
    L.frontPair d (A.P (L.carried d) z q) =
    A.P (L.power d).contragredient z (L.frontPair d q) :=
  (tensor_polynomial _ (L.outer_equiv d) _ _ _).symm

theorem last_contraction (hl : L.Rational) (hf : b = x.γ + ↑(d+1:ℕ))
    (a : ℤ) {q : (L.carried (d+1)).V} (hq : q ∈ L.contragredient.symWeight (d+1) A.γ) :
    A.contracted L d (x.v+1) q =
    (x.heightAt n d a:ℂ) • L.excessColumn d b (x.widthAt a) q +
      L.removePair d (A.carriedQ L (d+1) a q) := by
  have he := cap_difference (hl.power d) ((L.pairEmbedding d).weight hq.1) a b (a+x.u)
  have h₁ : (b:ℝ) - ↑(a+x.u) + a = ↑(x.v+1) + (d:ℝ) := by
    rw [hf,Row.γ]
    push_cast
    ring
  have h₂ : (↑((n:ℤ)+b-(a+x.u)+2*a-1):ℂ) = (x.heightAt n d a:ℂ) := by
    rw [hf,Row.γ,Row.height_cast]
    push_cast
    ring
  change (L.power d).cap (A.P (L.power d).contragredient _ (L.frontPair d q)) =
    _ • ((L.power d).traceK b (L.frontPair d q) -
      _ • (L.power d).cap (L.frontPair d q)) +
      (L.power d).cap (A.QQ (L.power d) a (L.frontPair d q)) at he
  rw [h₁,h₂] at he
  rw [contracted,comp_apply,excess_apply,traceLift,LinearMap.smul_apply,comp_apply,
    removePair,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    pairCap,comp_apply,comp_apply,comp_apply,pair_P,pair_Q,he,Row.widthAt,Complex.ofReal_intCast]
  module

end Order
end Upq.Angular
