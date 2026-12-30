import Upq.PermuteTypes
import Upq.DefiningRational

/-! # Relabelling the defining tensor factor together with the compact weights -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order.Relabel
variable {n : ℕ} {L : Space n} {A B : Order n} {π : Perm (Fin n)}
    (h : A.Relabel B π)
include h

theorem earlier_iff (i j : Fin n) : B.earlier (π i) (π j) ↔ A.earlier i j := by
  have he (i : Fin n) : B.σ.symm (π i) = A.σ.symm i := by
    apply B.σ.injective
    rw [Equiv.apply_symm_apply,h.pos,Equiv.apply_symm_apply]
  rw [earlier,earlier,he,he]

/-- Relabelling the defining factor is natural in the compact representation. -/
theorem map_polynomial {M : Space n} (f : L.V →ₗ[ℂ] M.V) (g : L.Bundle →ₗ[ℂ] M.Bundle)
    (hf : ∀ i j v, M.E (π i) (π j) (f v) = f (L.E i j v))
    (hg : ∀ i v, M.component (π i) (g v) = f (L.component i v)) (z : ℝ) (v : L.Bundle) :
    B.P M z (g v) = g (A.P L z v) := by
  have hb (v : L.Bundle) : B.below M (g v) = g (A.below L v) := by
    apply M.bundle_ext
    intro i
    obtain ⟨i,rfl⟩ := π.surjective i
    rw [hg,B.below_apply,A.below_apply,h.row,hg,← Equiv.sum_comp π]
    simp only [h.earlier_iff,hg,hf,map_add,map_smul,map_sum,apply_ite f,map_zero]
  have hu (v : L.Bundle) : B.above M (g v) = g (A.above L v) := by
    apply M.bundle_ext
    intro i
    obtain ⟨i,rfl⟩ := π.surjective i
    rw [hg,B.above_apply,A.above_apply,h.row,hg,← Equiv.sum_comp π]
    simp only [h.earlier_iff,hg,hf,map_add,map_smul,map_sum,apply_ite f,map_zero]
  have ht : B.T M z (g v) = g (A.T L z v) := by
    simp only [T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hu,map_sub,map_smul]
  rw [P,P,Module.End.mul_apply,Module.End.mul_apply,ht]
  simp only [U,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hb,map_sub,map_smul]

theorem poly (hl : L.Rational) {z : ℝ} (hp : B.PolyNonnegative L z) :
    A.PolyNonnegative L z := by
  obtain ⟨f,hi,hf⟩ := Space.External.permutation hl π
  let g : Module.End ℂ L.Bundle := L.assemble fun i ↦ f ∘ₗ L.component (π.symm i)
  have hg (i : Fin n) (v : L.Bundle) : L.component (π i) (g v) = f (L.component i v) := by
    unfold g
    rw [Space.assemble_apply,comp_apply,Equiv.symm_apply_apply]
  have he (i j : Fin n) (v : L.Bundle) :
      L.defining.E (π i) (π j) (g v) = g (L.defining.E i j v) := by
    apply L.bundle_ext
    intro k
    obtain ⟨k,rfl⟩ := π.surjective k
    simp only [L.defining_apply,hg,hf,Equiv.apply_eq_iff_eq,map_add,apply_ite f,map_zero]
  have hs (v w : L.Bundle) : ⟪g v,g w⟫_ℂ = ⟪v,w⟫_ℂ := by
    rw [L.bundle_inner,L.bundle_inner v,← Equiv.sum_comp π]
    simp only [hg,hi]
  have hh := h.map_polynomial f g hf hg z
  intro v hv
  have hw : g v ∈ L.defining.weight B.γ := by
    intro i
    obtain ⟨i,rfl⟩ := π.surjective i
    rw [h.weight,he,hv,map_smul]
  have hq := hp _ hw
  rw [hh,H,h.word,h.product hl.defining he,hs] at hq
  exact hq

end Upq.Angular.Order.Relabel
