import Upq.Aq.DeterminantLine
import Upq.Aq.SpectrumUnique
import Upq.GeneralCompact

/-! # Compact and infinitesimal characters of a determinant power -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour Langlands.RealCoveringGroups Finset
open scoped Classical TensorProduct
namespace Upq.Aq.DetPower
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q n : ℕ} (K : UnitaryPair p q) (k : ℤ)

theorem line_hc : (line K k).IsHarishChandra := by
  apply ((line K k).isHC_iff_of_simple (line_irreducible K k)).mpr
  let := (line K k).coaction
  intro m d _
  exact Module.Finite.of_injective
    (show TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] K.A₀) (Fin m → ℂ) (line K k).V →ₗ[ℂ]
        ((Fin m → ℂ) →ₗ[ℂ] (line K k).V) from
      ⟨⟨fun f ↦ f.toLinearMap,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩)
    TauCeti.Comodule.Hom.toLinearMap_injective

theorem entry_line {μ : Dominant p q} (h : K.Occurs (line K k) μ) (i : Index p q) :
    entry μ.val i = k := by
  obtain ⟨x,hx,hn⟩ := (K.occurs_iff_highest _ (line_hc K k) μ).mp h
  have he := hx i i (by cases i <;> exact le_rfl)
  rw [if_pos rfl,UnitaryPair.units,line_action] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast,← smul_left_inj hn]
  simpa [UnitaryMatrixCoordinates.generatorUnit] using he.symm

private def entries (k : ℤ) (n : ℕ) (i : Fin n) : ℤ := k + n - 1 - i.val

private theorem row (n : ℕ) : (List.ofFn (entries k n) : Multiset ℤ) = string k n := by
  induction n with
  | zero => simp [string]
  | succ n ih =>
    have he : (fun i : Fin n ↦ entries k (n+1) i.succ) = entries k n := by
      funext i; unfold entries; simp; omega
    rw [List.ofFn_succ,he,← Multiset.cons_coe,ih]
    simp [entries,string,Multiset.range_succ,← add_assoc]

theorem line_spectrum : Spectrum K (line K k) (string k (p+q)) := by
  refine ⟨_,row k _,Central.row_iff.mpr ?_⟩
  let d := K.coords.matrixAction (line K k)
  have ha (X) (x) : d X x = ((k:ℂ) * X.trace) • x := by
    change (line K k).action (K.coords.lie.symm X) x = _
    rw [line_action,K.coords.lie.apply_symm_apply]
  intro z v
  let η := fun i ↦ Central.parameter (entries k (p+q)) i - matrixStandardRho _ i
  refine enveloping_evaluation_of_positive_congruence
    (matrixDiagonalLie _) (matrixLowerStrictLie _) d LinearMap.id (matrixCartanLieCharacter _ η)
    ?_ ?_ z.val _ (lowerCartanProjection_spec _ z) v
  · intro X x
    have ht : X.val.trace = 0 := sum_eq_zero (fun i _ ↦ X.property i i le_rfl)
    simp [ha,ht]
  intro H x
  have he (i) : η i = k := by
    simp only [η,Central.parameter,entries,matrixStandardRho]
    push_cast
    ring
  change d H.val x = (∑ i, η i * H.val i i) • x
  simp only [ha,he,← mul_sum,Matrix.trace,Matrix.diag_apply]

end Upq.Aq.DetPower
end
