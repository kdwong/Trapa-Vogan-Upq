import Upq.Connected

/-! # Simultaneous action on two inequivalent simple modules -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ}

namespace CompactProduct
open UniversalEnvelopingAlgebra CategoryTheory

variable (G : UnitaryPair p q) {X Y : Representations.{0} G.pair}
local notation "𝓤" => UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)

/-- Only one vector in each summand is prescribed. -/
theorem simultaneous_density (hi : X.IsIrreducible) (hj : Y.IsIrreducible)
    (hn : ¬Nonempty (X ≅ Y)) (x : X.V) (y : Y.V) :
    ∃ u : 𝓤, lift ℂ (G.coords.matrixAction X) u x = x ∧
      lift ℂ (G.coords.matrixAction Y) u y = 0 := by
  classical
  let := finiteTangent G.pair
  let := X.envelopingModule
  let := Y.envelopingModule
  let := X.envelopingScalarTower
  let := Y.envelopingScalarTower
  let := X.enveloping_isSimpleModule_of_connected G.algebraic.separates (connectedPair G) hi
  let := Y.enveloping_isSimpleModule_of_connected G.algebraic.separates (connectedPair G) hj
  have h : ¬ Nonempty (X.V ≃ₗ[UniversalEnvelopingAlgebra ℂ G.g] Y.V) := by
    rintro ⟨e⟩
    exact hn ⟨Representations.isoOfLinearEquiv (e.restrictScalars ℂ)
      (X.intertwines_restrictScalars_of_enveloping G.algebraic.separates (connectedPair G) e.toLinearMap)⟩
  obtain ⟨a,hx,hy⟩ := exists_smul_id_and_zero_on_finite_sets h {x} {y}
  exact ⟨_,(LinearMap.congr_fun (matrix_lift G X a) x).trans (hx x (by simp)),
    (LinearMap.congr_fun (matrix_lift G Y a) y).trans (hy y (by simp))⟩

theorem iso_of_annihilator (hi : X.IsIrreducible) (hj : Y.IsIrreducible)
    {x : X.V} {y : Y.V} (hx : x ≠ 0) (_hy : y ≠ 0)
    (h : ∀ u : 𝓤, orbit G Y y u = 0 → orbit G X x u = 0) : Nonempty (X ≅ Y) := by
  by_contra hn
  obtain ⟨u,hu,hv⟩ := simultaneous_density G hi hj hn x y
  exact hx (hu.symm.trans (h u hv))

end CompactProduct
end Upq.Aq

end
