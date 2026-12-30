import Upq.Tangent
import Upq.Distance
import ClassicalFPP.CompactTypeDescent
import AlgebraicFPP.UnitaryTwoRowEntries

/-! # The central character and the sum of compact weight coordinates -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour ClassicalFPP.RationalComodule Matrix
open scoped TensorProduct

namespace Upq

attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ}

theorem identity_central : UniversalEnvelopingAlgebra.ι ℂ (1 : UnitaryMatrixLie p q) ∈
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)) := by
  apply (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι ℂ _).mpr
  intro x
  rw [← LieHom.map_lie, LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self, map_zero]

namespace Aq.Rows

def highestWeight (μ : Dominant p q) (t : Fin (p+q) → ℂ) : ℂ :=
  (∑ i, (μ.val.top i : ℂ) * t (first q i)) +
    ∑ j, (μ.val.bottom j : ℂ) * t (second p j)

end Aq.Rows

namespace UnitaryPair
open Aq.Rows

variable (G : UnitaryPair p q) (X : Representations.{0} G.pair)

theorem identity_action (h : G.IntegralCharacter X) :
    ∃ c : ℂ, ∀ v, G.coords.matrixAction X 1 v = c • v := by
  obtain ⟨_, ⟨_, hz⟩, _⟩ := h
  obtain ⟨c, _, hc⟩ := hz ⟨_, identity_central⟩
  refine ⟨c, fun v ↦ ?_⟩
  simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using hc v

/-- The image of a highest vector under any nonzero compact intertwiner. -/
theorem compact_eigenvector {μ : Dominant p q} (ho : G.Occurs X μ) :
    ∃ v : X.V, v ≠ 0 ∧ ∀ x : G.g,
      (∀ i j, i ≠ j → G.coords.lie x i j = 0) →
      X.action x v = highestWeight μ (G.coords.lie x).diag • v := by
  let := (G.rep μ).action
  let := X.coaction
  obtain ⟨f,hf⟩ := ho
  obtain ⟨v,hv,hd,_⟩ := G.coords.highest_units G.highest μ.1 μ.2
  have hi := simple_hom_injective (G.rep μ).action X.coaction (G.rep μ).simple.2 f hf
  refine ⟨f v,(map_ne_zero_iff f hi).mpr hv,?_⟩
  intro x hx
  obtain ⟨D,rfl⟩ : ∃ D, G.pair.inclusion D = x :=
    (compact_iff G _).mpr fun i j h ↦ hx i j (fun e ↦ h (by rw [e]))
  have hdiag : (G.coords.lie (G.pair.inclusion D)).IsDiag := fun _ _ e ↦ hx _ _ e
  have he := hd D _ hdiag.diagonal_diag.symm
  rw [UnitarySection.sum_matrix_entries] at he
  rw [X.differential,differential_natural D f v]
  exact (congrArg f he).trans (map_smul f _ _)

/-- The infinitesimal scalar matrix acts on a highest vector of an occurring
type by the sum of its two rows. -/
theorem total_eigenvalue {μ : Dominant p q} (ho : G.Occurs X μ) :
    ∃ v : X.V, v ≠ 0 ∧ G.coords.matrixAction X 1 v = (total μ.val : ℂ) • v := by
  obtain ⟨v,hv,h⟩ := G.compact_eigenvector X ho
  refine ⟨v,hv,?_⟩
  have he := h (G.coords.lie.symm 1) (by rw [G.coords.lie.apply_symm_apply]; exact fun _ _ e ↦ one_apply_ne e)
  simpa only [G.coords.lie.apply_symm_apply,highestWeight,diag_apply,one_apply_eq,mul_one,total,
    Fintype.sum_sum_type,entry_top,entry_bottom,Complex.ofReal_add,Complex.ofReal_sum] using! he

theorem total_eq {μ τ : Dominant p q} (h : G.IntegralCharacter X)
    (hμ : G.Occurs X μ) (hτ : G.Occurs X τ) : total μ.val = total τ.val := by
  obtain ⟨c, hc⟩ := G.identity_action X h
  have eval (ν : Dominant p q) (ho : G.Occurs X ν) : (total ν.val : ℂ) = c := by
    obtain ⟨v, hv, he⟩ := G.total_eigenvalue X ho
    exact smul_left_injective ℂ hv (he.symm.trans (hc v))
  exact Complex.ofReal_injective ((eval μ hμ).trans (eval τ hτ).symm)

end UnitaryPair

/-- Section 2, including the common-total assertion for the whole K-spectrum. -/
theorem Datum.first_iff (D : Datum) {μ : D.Weight} (ho : D.G.Occurs D.X μ) :
    First D.τ.val μ.val ↔ delta μ.val D.τ.val = 1 :=
  D.first_iff_delta_one ho (D.G.total_eq D.X D.integral ho D.lowest.1)

end Upq
