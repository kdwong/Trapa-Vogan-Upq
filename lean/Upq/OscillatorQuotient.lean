import Upq.OscillatorIntegral
import Upq.SimpleQuotient

/-! # The algebraic theta lift as a quotient of the ABPTV module -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}

/-- Algebraic actions of the two groups with commuting Lie algebra actions. -/
structure Joint (D : Datum) (r s : ℕ) where
  G : UnitaryPair r s
  B : Representations.{0} G.pair
  ρ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ B.V
  commute : ∀ Z U x, B.action U (ρ Z x) = ρ Z (B.action U x)
  sourceCompact : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] D.G.A₀) B.V
  compatible : D.G.pair.Compatible sourceCompact ρ

namespace Joint
variable (J : Joint D r s)

abbrev source : Representations.{0} D.G.pair :=
  ofCoefficients (ModuleCat.of ℂ J.B.V) J.ρ J.sourceCompact J.compatible

def relations : Submodule ℂ J.B.V := Submodule.span ℂ {v | ∃ Z x, J.ρ Z x = v}

theorem stable : J.G.StableLie J.B J.relations := by
  intro U x hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨Z,y,rfl⟩ := hv
    exact Submodule.subset_span ⟨Z,J.B.action U y,(J.commute Z U y).symm⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def subrepresentation := Aq.CompactProduct.jointSubspace J.G J.relations J.stable

def lift : Representations.{0} J.G.pair := GK.quotient (X := J.B) J.subrepresentation

def projection : J.B ⟶ J.lift := GK.projection (X := J.B) J.subrepresentation

abbrev map := linearMap J.projection

theorem onto : Function.Surjective J.map := J.relations.mkQ_surjective

theorem kernel : LinearMap.ker J.map = J.relations := by
  ext x
  exact Submodule.Quotient.mk_eq_zero J.relations

theorem equivariant (i j : Index r s) (x : J.B.V) :
    J.map (J.G.units J.B i j x) = J.G.units J.lift i j (J.map x) :=
  (morphism_intertwines J.projection).1 _ x

end Joint
end Upq.Oscillator
end
