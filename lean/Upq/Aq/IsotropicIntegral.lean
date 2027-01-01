import Upq.Aq.IsotropicDensity
import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives
import ClassicalFPP.CompactHopfIntegral

/-! # Integration of a density on the compact realization -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open Axial RationalComodule CompactHecke TauCeti.Comodule
local notation "B" => (ℂ ⊗[ℝ] G.A₀)
local notation "I" => AllSlots n h
local notation "τ" => G.context.conjugation

/-- Matrix coefficient of the compact group with prescribed evaluation. -/
def coefficient (T : Representations.{0} G.pair) (f : T.V →ₗ[ℂ] ℂ) : T.V →ₗ[ℂ] B :=
  letI := T.coaction
  matrixCoefficientLinear f

theorem coefficient_point (f : T.V →ₗ[ℂ] ℂ) (v : T.V) (k : G.K) :
    (G.points k).ofConv (coefficient T f v) = f (atPoint (G.points k).ofConv T.coaction v) :=
  matrixCoefficient_atPoint T.coaction (G.points k) f v

def entry (a : Axial p n h) (G : UnitaryPair p n) (i j : I) : G.g →ₗ[ℂ] ℂ where
  toFun Z := a.entries G Z i j
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl

def adjointCoefficient (G : UnitaryPair p n) (l : G.g →ₗ[ℂ] ℂ) (Z : G.g) : ℂ ⊗[ℝ] G.A₀ :=
  letI := G.pair.adjoint
  matrixCoefficient l Z

theorem product_derivative (l : G.g →ₗ[ℂ] ℂ) (f : T.V →ₗ[ℂ] ℂ) (Z : G.g) (v : T.V)
    (D : AlgebraicGroupLieAlgebra ℂ B) (k : G.K) :
    let Y := atPoint (G.points k).ofConv G.pair.adjoint Z
    let w := atPoint (G.points k).ofConv T.coaction v
    (G.points k).ofConv (compactLeftDifferential D (adjointCoefficient G l Z * coefficient T f v)) =
      l ⁅G.pair.inclusion D,Y⁆ * f w + l Y * f (T.action (G.pair.inclusion D) w) := by
  let _ := G.pair.adjoint
  let _ := T.coaction
  have he (x : G.g) : lieAction G.g D x = ⁅G.pair.inclusion D,x⁆ :=
    G.algebraic.adjoint_differential D x
  have hT (x : T.V) : lieAction T.V D x = T.action (G.pair.inclusion D) x :=
    (LinearMap.congr_fun (T.differential D) x).symm
  change (G.points k).ofConv (compactLeftDifferential D
    (matrixCoefficient (C := B) l Z * matrixCoefficient (C := B) f v)) = _
  rw [compactLeftDifferential_mul G.algebraic.separates,
    compactLeftDifferential_matrixCoefficient G.pair.adjoint,
    compactLeftDifferential_matrixCoefficient T.coaction,map_add,map_mul,map_mul,
    matrixCoefficient_atPoint G.pair.adjoint (G.points k),
    matrixCoefficient_atPoint T.coaction (G.points k),
    matrixCoefficient_atPoint G.pair.adjoint (G.points k),
    matrixCoefficient_atPoint T.coaction (G.points k),LinearMap.comp_apply,LinearMap.comp_apply,he,hT]

def average (G : UnitaryPair p n) : (ℂ ⊗[ℝ] G.A₀) →ₗ[ℂ] ℂ := (compactIntegral G.points G.continuous).ofConv

theorem average_derivative (D : AlgebraicGroupLieAlgebra ℂ B) (x : B) :
    average G (compactLeftDifferential D x) = 0 :=
  compactLeftDifferential_functional_zero (average G)
    (compactIntegral_isLeftIntegral G.points G.continuous G.separate) D x

end Upq.Aq.Pf.Isotropic
end
