import Upq.LinkAdjoint
import Upq.SymmetricWeight

/-! # Stability of symmetric tensors under the mixed operators -/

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
variable {v : (L.carried d).V}

theorem deficit_shuffle (σ : Perm (Fin d)) (r : ℝ) (p : (L.carried d).V) :
    L.contragredient.shuffle σ (deficit L d r p) =
    deficit L d r (L.contragredient.shuffle σ p) := by
  rw [deficit_apply,deficit_apply,map_sub,map_smul,map_sum]
  congr 1
  rw [← Equiv.sum_comp σ (fun j ↦ L.link j (L.contragredient.shuffle σ p))]
  exact sum_congr rfl fun k _ ↦ L.link_shuffle σ k p

theorem deficit_mem (hv : v ∈ L.contragredient.symWeight d γ) (r : ℝ) :
    deficit L d r v ∈ L.contragredient.symWeight d γ := by
  refine ⟨map_weight _ (deficit_equiv L d r) hv.1,?_⟩
  intro i j hij
  rw [deficit_shuffle,← map_smul,hv.2 i j hij]

include hl in
theorem carried_mem (hv : v ∈ L.contragredient.symWeight d A.γ) (z : ℝ) :
    A.carriedQ L d z v ∈ L.contragredient.symWeight d A.γ := by
  refine ⟨A.carried_weight L hl hv.1 z,?_⟩
  intro i j hij
  rw [permute_Q,← map_smul,hv.2 i j hij]

include hl in
theorem positive_fused_mem (ha : A.Presents D) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b) {w : (L.power d).V} (hw : w ∈ L.symWeight d A.γ) :
    A.fused L b 1 d w ∈ L.symWeight d A.γ :=
  ⟨A.fused_weight hl hw.1 _ _,fused_symmetry ha hl hp hb (Or.inl rfl) hw.1 hw.2⟩

end Order
end Upq.Angular
