import Upq.AttachedMetric
import Upq.ContractInequality
import Upq.FusedSymmetry

/-! # The mixed inequality on symmetric tensors before taking adjoints -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
open Hermitian.Fusion
variable (hl : L.Rational) (i : Fin (d+1))

def deficit (L : Space n) (d : ℕ) (r : ℝ) : Module.End ℂ (L.carried d).V :=
  (r:ℂ) • 1 - ∑ j : Fin d, L.link j

theorem deficit_apply (L : Space n) (r : ℝ) (v : (L.carried d).V) :
    deficit L d r v = (r:ℂ) • v - ∑ j : Fin d, L.link j v := by
  rw [deficit,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,LinearMap.sum_apply]

theorem deficit_val (p : (L.carried (d+1)).weight γ) (r : ℤ) :
    ((((r:ℂ)+d) • p - ∑ i : Fin (d+1), L.links γ i p) : (L.carried (d+1)).weight γ).val =
    deficit L (d+1) (r+d) p.val := by
  rw [deficit_apply,Submodule.coe_sub,Submodule.coe_smul_of_tower,Submodule.coe_sum,
    Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_natCast]
  rfl

include hl
theorem mixed_power (ha : A.Presents D) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b) (hq : Opposition.polynomial (dual D) a)
    (hm : A.mixedSign (L.power d) b a) (hr : 0 < (n:ℤ)+a+b-1)
    {w : (L.carried (d+1)).V} (hw : w ∈ (L.carried (d+1)).weight A.γ)
    (hs : L.contragredient.Signed (d := d+1) 1 w) :
    0 ≤ (⟪A.H (L.carried (d+1)) (A.carriedQ L (d+1) a
      (deficit L (d+1) (↑((n:ℤ)+a+b-1)+d) (A.fused L.contragredient b 1 (d+1) w))),w⟫_ℂ).re := by
  let p : (L.carried (d+1)).weight A.γ := ⟨w,hw⟩
  have h := (L.contractions hl A b d).inequality
    (fusion hl.contragredient ha hp hb (Or.inl rfl) d) hr
    (carried_psd hl ha hq) (carried_swap hl ha a) (fun i s ↦ joined_symm hl i ha a b s)
    (fun i ↦ joined_positive hl i ha hm) (x := p) (fun i j hij ↦ Subtype.ext (hs i j hij))
  change 0 ≤ (⟪(A.carriedMetric hl (d+1) a _).val,p.val⟫_ℂ).re at h
  rw [carriedMetric_val,deficit_val,products_val] at h
  exact h

end Order
end Upq.Angular
