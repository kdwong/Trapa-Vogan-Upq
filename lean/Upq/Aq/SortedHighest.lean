import Upq.Aq.CompactTriangle
import Upq.Aq.Support

/-! # The extreme vector for an ordered pair of compact rows -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq.Rows
attribute [local instance] AlgHom.convGroup
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {J : Columns} (G : UnitaryPair p q) (μ : Dominant p q)
local notation "ι" => Fin (p+q)

private theorem extreme :
    ∃ v : ((G.rep μ).tangentObject G.pair).V, v ≠ 0 ∧ ∀ x : compactLie G,
      (∀ i j : ι, j < i → G.coords.lie x.val i j = 0) →
      ((G.rep μ).tangentObject G.pair).action x v = highestWeight μ (G.coords.lie x.val).diag • v := by
  obtain ⟨v,hv,hd,hr⟩ := G.coords.compact_highest G.highest μ.val μ.property
  refine ⟨v,hv,?_⟩
  intro x hx
  let t := (G.coords.lie x.val).diag
  have hdiag : ((G.rep μ).tangentObject G.pair).action (diag G t) v = highestWeight μ t • v := by
    obtain ⟨D,hD⟩ := full G (diag G t)
    have he : G.coords.lie (G.pair.inclusion D) = Matrix.diagonal t :=
      (congrArg (fun y : compactLie G ↦ G.coords.lie y.val) hD).trans (diag_matrix G t)
    have h := hd D
    simp only [he,Matrix.diagonal_apply_eq,Complex.ofReal_zero,sub_zero] at h
    rw [← hD]
    refine (UnitaryMatrixCoordinates.tangentObject_action (G.rep μ) D v).trans ?_
    exact h (by intro a b h; simp [h]) (by intro a b h; simp [h])
  suffices ((G.rep μ).tangentObject G.pair).action (x - diag G t) v = 0 by
    rw [map_sub] at this
    change ((G.rep μ).tangentObject G.pair).action x v - ((G.rep μ).tangentObject G.pair).action (diag G t) v = 0 at this
    rw [hdiag] at this
    exact sub_eq_zero.mp this
  obtain ⟨D,hD⟩ := full G (x - diag G t)
  have he : G.coords.lie (G.pair.inclusion D) =
      G.coords.lie x.val - Matrix.diagonal t := by
    rw [show G.pair.inclusion D = x.val - (diag G t).val from congrArg Subtype.val hD,
      map_sub,diag_matrix]
  have h (i j : ι) (hle : j ≤ i) : G.coords.lie (G.pair.inclusion D) i j = 0 := by
    rw [he,Matrix.sub_apply]
    rcases hle.eq_or_lt with rfl|hlt
    · simp [t]
    rw [hx _ _ hlt,Matrix.diagonal_apply_ne _ hlt.ne',sub_zero]
  rw [← hD]
  refine (UnitaryMatrixCoordinates.tangentObject_action (G.rep μ) D v).trans ?_
  apply hr
  · intro a b hn
    exact h _ _ (Fin.le_def.mpr (Fin.le_def.mp (le_of_not_gt hn)))
  intro a b hn
  exact h _ _ (Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp (le_of_not_gt hn)) p))

variable (R : Equiv.Perm (Fin (p+q)))

theorem permuted_weight (t : ι → ℂ) :
    (∑ i, μ.val.matrixEntry (R.symm i) * t i) = highestWeight μ (t ∘ R) := by
  rw [← Equiv.sum_comp R]
  simp only [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp [UnitaryWeight.matrixEntry,highestWeight,first,second]

variable {G} (P : Parabolic G J) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))

theorem reordered_highest :
    ∃ u : ((G.rep μ).tangentObject G.pair).V, u ≠ 0 ∧ ∀ x, P.triangular (reorder σ τ) x →
      ((G.rep μ).tangentObject G.pair).action x.val u = highestWeight μ ((G.coords.lie x.val.val).diag ∘ reorder σ τ) • u := by
  obtain ⟨v,hv,h⟩ := extreme G μ
  let k := permutation G σ τ
  let f := atPoint k⁻¹.ofConv ((G.rep μ).tangentObject G.pair).coaction
  refine ⟨f v,?_,?_⟩
  · have hi : Function.Injective f := (LinearMap.GeneralLinearGroup.toLinearEquiv
      ((pointRepresentation ((G.rep μ).tangentObject G.pair).coaction).asGroupHom k⁻¹)).injective
    exact fun e ↦ hv (hi (e.trans (map_zero f).symm))
  intro x hx
  let y := atPoint k.ofConv (pair G).adjoint x.val
  have he : G.coords.lie y.val = (G.coords.lie x.val.val).submatrix
      (reorder σ τ) (reorder σ τ) := conjugate_matrix G σ τ x.val
  have hy : atPoint k⁻¹.ofConv (pair G).adjoint y = x.val := by
    unfold y
    rw [← atPoint_convMul,inv_mul_cancel,atPoint_convOne]
  have hz := h y (by
    intro i j hij
    rw [he,Matrix.submatrix_apply]
    apply hx
    simp only [Equiv.symm_apply_apply,hij])
  have ha := ((G.rep μ).tangentObject G.pair).atPoint_action k⁻¹.ofConv y v
  erw [hy,hz,map_smul,he] at ha
  exact ha.symm

end Upq.Aq.Rows
end
