import ClassicalFPP.CompactHopfIntegral
import ClassicalFPP.ComplexPointHom

/-! Real compact realizations of complex algebraic groups. -/
noncomputable section
open scoped Classical TensorProduct
namespace ClassicalFPP.ABPTV
open RationalComodule
/-- A compact group of real points whose evaluations separate the
complex coordinate functions. -/
structure CompactRealization (A₀ : Type) [CommRing A₀] [HopfAlgebra ℝ A₀] where
  K : Type
  [grp : Group K]
  [top : TopologicalSpace K]
  [cont : IsTopologicalGroup K]
  [sep : T2Space K]
  [compact : CompactSpace K]
  point : K →* WithConv (A₀ →ₐ[ℝ] ℝ)
  separating : SeparatingPointFamily fun k ↦ complexPoint A₀ (point k).ofConv
  regular : ∀ a, Continuous fun k ↦ complexPoint A₀ (point k).ofConv a

attribute [instance] CompactRealization.grp CompactRealization.top CompactRealization.cont
  CompactRealization.sep CompactRealization.compact

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]

namespace CompactRealization
variable (K : CompactRealization A₀)

def complexPoints : K.K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) :=
  (complexPointHom A₀).comp K.point

include K in
theorem algebraicPoints : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
  fun a b h ↦ K.separating a b fun k ↦ h _

include K in
theorem linearlyReductive : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀) := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  exact CompactHecke.isLinearlyReductive_of_compactPoints K.complexPoints K.regular K.separating

end CompactRealization

end ClassicalFPP.ABPTV
