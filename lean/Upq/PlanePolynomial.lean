import Upq.PlaneMap
import Upq.Realization

/-! # Intertwining the multiplicity polynomials in two inducing orders -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T T' : Representations.{0} G.pair}
    {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}

namespace Angular.Order

def reorder (A : Order n) (σ : Equiv.Perm (Fin n)) : Order n := ⟨A.row,σ⟩

theorem polynomial_swap (A : Order n) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i.val+1 = j.val) (ht : A.ν (σ j) ≤ A.ν (σ i))
    {L : Space n} (hl : L.Rational) {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (z : ℝ) :
    L.defining.exchange A.γ (σ i) (σ j) (A.ν (σ i)-A.ν (σ j)) ((A.reorder σ).P L z x) =
    (A.reorder (σ * Equiv.swap i j)).P L z
      (L.defining.exchange A.γ (σ i) (σ j) (A.ν (σ i)-A.ν (σ j)) x) := by
  obtain ⟨G⟩ := External.standardPair n n
  obtain ⟨T,T',F,F',J,u,hJ,hu,he⟩ := External.adjacentFlags G le_rfl A.γ A.ν σ i j hi ht
  obtain ⟨C,hC,hc,_⟩ := F.picture (A := A.reorder σ)
  obtain ⟨B,hB,_⟩ := F'.picture (A := A.reorder (σ * Equiv.swap i j))
  have hf : F.a.Differential (G.units T) A.γ A.ν σ C.ev := hC.symm ▸ F.differential
  have hg : F'.a.Differential (G.units T') A.γ A.ν (σ * Equiv.swap i j) B.ev :=
    hB.symm ▸ F'.differential
  have hm : Picture.PlaneMap C B (σ i) (σ j) (A.ν (σ i)-A.ν (σ j)) ((u 0)⁻¹ • J) := by
    constructor
    · intro a b v
      rw [LinearMap.smul_apply,LinearMap.smul_apply,hJ,map_smul]
    · intro M hM R y hr l hy v
      have hh : 0 ≤ A.ν (σ i)-A.ν (σ j) := sub_nonneg.mpr ht
      obtain ⟨a,ha,ha'⟩ := hu.normalize hh l
      rw [LinearMap.smul_apply,map_smul,smul_eq_mul,hB,hC,
        he M hM R hr.1 y (by rw [← hC]; exact hr.2.2) l hy,← mul_assoc,ha',
        beta_normalize _ _ hh ha]
  have hne : σ i ≠ σ j := σ.injective.ne (by omega)
  obtain ⟨S,hs⟩ := hc.lift L.defining hl.defining x hx
  have h₁ := hm.exchange hc hne hl.defining
    (hs.polynomial (A := A.reorder σ) hf hl z)
  have h₂ := (hm.exchange hc hne hl.defining hs).polynomial
    (A := A.reorder (σ * Equiv.swap i j)) hg hl z
  rw [hm.auxiliary (L := L)] at h₁
  exact ext_inner_right ℂ fun v ↦ (h₁.2.2 v).symm.trans (h₂.2.2 v)

end Angular.Order
end Upq
