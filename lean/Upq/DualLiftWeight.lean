import Upq.DualTailMap
import Upq.SymmetricImage

/-! # The old components of the enlarged weight space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space

theorem front_add_old (γ : Weight n) (b : ℤ) (i : Fin n) :
    frontWeight (γ+box i) b = frontWeight γ b + box i.succ := by
  funext j
  cases j using Fin.cases <;> simp [box,(Fin.succ_ne_zero i).symm]

theorem slice_symmetric {w : (L.power d).Bundle}
    (hw : ∀ i, (L.power d).component i w ∈ L.symWeight d (γ+box i)) :
    L.innerDual d w ∈ L.contragredient.symWeight d γ := by
  refine ⟨map_weight _ (L.inner_equiv d)
    (((L.power d).contragredient_weight _ _).mpr (fun i ↦ (hw i).1)),?_⟩
  intro i j _
  rw [Complex.ofReal_one,one_smul]
  apply (L.outerEmbedding d).injective
  change L.outerDual d _ = L.outerDual d _
  rw [outer_permute,outer_inner]
  apply (L.power d).bundle_ext
  intro k
  rw [tensor_component,(hw k).2.invariant]

theorem HeadFace.oldLift_preimage (F : L.HeadFace M b) (hl : L.Simple δ)
    (hm : M.Simple (frontWeight δ b)) {v : M.Bundle}
    (hv : v ∈ M.contragredient.weight (frontWeight γ (b-d))) :
    ∃ w ∈ L.contragredient.symWeight d γ,
      F.toHeadMap.oldLift hm.rational d w = M.remainder 0 v := by
  have hi (i : Fin n) : M.component i.succ v ∈ M.weight (frontWeight (γ+box i) (b-d)) := by
    rw [front_add_old]
    exact (M.contragredient_weight _ _).mp hv i.succ
  choose y hy he using fun i ↦ F.sym_preimage hl hm (hi i)
  let w : (L.power d).Bundle := WithLp.toLp 2 y
  refine ⟨L.innerDual d w,slice_symmetric (L := L) (d := d) (w := w) hy,?_⟩
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [F.toHeadMap.oldLift_apply,dualSlice,comp_apply,outer_inner,M.remainder_apply,
    Fin.zero_succAbove]
  exact he i

end Space
end Upq.Angular
