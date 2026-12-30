import ClassicalFPP.OrdinaryFineCharacters
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.PairTrivialCoefficients
import ClassicalFPP.SectionFourNormalizedStagesInput
import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum
import ClassicalFPP.SectionFourOriginalBottomInput
import ClassicalFPP.InjectiveCorestriction

/-! The common ordinary-induction correspondence of Salamanca-Riba and
Vogan, Proposition 4.2 and Theorem 4.3, with the separately supplied
fine-principal-series existence assertion of Proposition 4.1(c).

All external assertions below are propositions supplied to applications.
No axiom asserting any of these propositions is introduced. Ordinary
normalization uses the half-density character, whereas normalized
cohomological induction uses the full nilradical determinant.
-/

noncomputable section
open Langlands.HarishChandra ClassicalFPP.SectionFour
open CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 700000
set_option maxRecDepth 2048

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

section ZeroFinePrincipal

open LieAlgebra Langlands.RealCoveringGroups
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification
local notation "P₀" => originalSymplecticCartanPair r
local notation "D₀" => originalNativeCompactWeightData r
local notation "b₀" => originalNativeFullWeightBasis r

variable {B₀ t : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  [LieRing t] [LieAlgebra ℂ t] (T : GKCoordinates B₀ t) [T.Presentation]

/-- Structural ordinary-induction coordinates for a zero-content original
symplectic factor. The compact inducing Cartan is finite. Its continuous
parameter acts through the actual split projection in `split`.
Applications must construct these data from the original minimal real
parabolic; the existence assertion below does not construct that geometry. -/
structure ZeroFinePrincipalData where
  induction : NormalizedData (P₀).pairCoordinates T
  split : SplitData induction (Fin r → ℂ)
  finite_compact : FiniteDimensional ℂ B₀
  compact_lie_zero : ∀ x : t, x = 0
  cayley : Matrix.symplecticGroup (Fin r) ℂ
  cartanLift : originalNativeFullCartan r →ₗ⁅ℂ⁆ induction.parabolicData.parabolic
  cartan_split : ∀ H, split.projection (cartanLift H) = originalNativeFullCartanCoordinates r H
  cartan_conjugation : ∀ H,
    ((originalNativeSymplecticMatrixCoordinates r).lie
      ((cartanLift H : induction.parabolicData.parabolic) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ)).val =
      (cayley : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) *
        ((originalNativeSymplecticMatrixCoordinates r).lie H.val).val *
          ((cayley⁻¹ : Matrix.symplecticGroup (Fin r) ℂ) :
            Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)
  cartan_real : ∀ x : Fin r → ℝ, ∃ Y : LieAlgebra.Symplectic.sp (Fin r) ℝ,
    ((cartanLift (originalNativeFullCartanParameter r x) : induction.parabolicData.parabolic) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) = (1 : ℂ) ⊗ₜ[ℝ] Y
  parabolic_support : ∀ X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ,
    X ∈ induction.parabolicData.parabolic ↔
      ∀ i j : Fin r ⊕ Fin r,
        signedRealDiagonal (fun k : Fin r ↦ (r : ℝ) - k.val) i <
          signedRealDiagonal (fun k : Fin r ↦ (r : ℝ) - k.val) j →
        (((cayley⁻¹ : Matrix.symplecticGroup (Fin r) ℂ) :
          Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) *
            ((originalNativeSymplecticMatrixCoordinates r).lie X).val *
              (cayley : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)) i j = 0

namespace ZeroFinePrincipalData

variable {r T} (N : ZeroFinePrincipalData r T)

/-- The actual normalized fine principal-series Harish--Chandra module
at the specified continuous inducing character. -/
def principal (γ : Representations.{0} T) (ν : Module.Dual ℂ (Fin r → ℂ)) :
    Representations.{0} (P₀).pairCoordinates :=
  (N.induction.parameterFunctor (N.split.character ν) (P₀).preservesBracket).obj γ

/-- Coordinates of the actual split inducing differential. -/
def splitCoordinate (ν : Module.Dual ℂ (Fin r → ℂ)) (i : Fin r) : ℂ :=
  ν (Pi.single i 1)

/-- The parameter `(0,ν)` in the fixed original native Cartan frame.
Its coordinates are defined from the split inducing character, independently
of every infinitesimal parameter of a selected constituent. -/
def parameterWeight (ν : Module.Dual ℂ (Fin r → ℂ)) :
    Module.Dual ℂ (originalNativeFullCartan r) :=
  (b₀).equivFun.symm (splitCoordinate ν)

theorem parameterWeight_coordinates (ν : Module.Dual ℂ (Fin r → ℂ)) (i : Fin r) :
    (b₀).repr (parameterWeight ν) i = splitCoordinate ν i :=
  congrFun ((b₀).equivFun.apply_symm_apply (splitCoordinate ν)) i

/-- Actual occurrence of the fine inducing character in the restriction
of the prescribed compact type to the finite compact inducing Cartan. -/
def FineOccurs (γ : Representations.{0} T)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) : Prop :=
  ∃ f : γ.V →ₗ[ℂ] (Fin δ.dim → ℂ), f ≠ 0 ∧
    (corestrictRationalComodule N.induction.parabolicData.compact.coordinate.toCoalgHom
      δ.action).coact.comp f = (f.rTensor B₀).comp γ.coact

/-- The zero-compact-parameter specialization of the separately authorized
SRV Proposition 4.1(c). For the GIVEN original irreducible module and each
occurring fine character, it supplies a genuine split parameter, an actual
principal-series subquotient realization of the SAME module, and its exact
Harish--Chandra parameter `(0,ν)`. No assertion is made here for modules
identified only by lowest weights or central characters. This proposition
is an external input; no axiom asserting it is introduced. -/
def Proposition41cStatement : Prop :=
  ∀ (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)),
    (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible → (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ →
    (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))) →
    IsCompactParameter μ 0 →
    ∀ (γ : Representations.{0} T), IsFineAt γ 0 → Module.finrank ℂ γ.V = 1 → N.FineOccurs γ δ →
      ∃ ν : Module.Dual ℂ (Fin r → ℂ),
        Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (N.principal γ ν) ∧
          HasInfinitesimalCharacter Y.obj.lieAction
            ((originalLowestPositiveCartan r μ hμ).centralCharacter (parameterWeight ν))

/-- The authorized principal-series existence theorem identifies the
absolute residual spectrum with genuine split inducing coordinates.
Reality is deduced from the given real infinitesimal parameter. -/
theorem exists_actual_split_parameter_absoluteSpectrum
    (h41 : N.Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible) (hlow : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hδ : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    (hzero : IsCompactParameter μ 0)
    (γ : Representations.{0} T) (hγ : IsFineAt γ 0)
    (hdim : Module.finrank ℂ γ.V = 1) (hocc : N.FineOccurs γ δ)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r μ hμ).centralCharacter ψ))
    (hreal : ∀ i, ((b₀).repr ψ i).im = 0) :
    ∃ ν : Module.Dual ℂ (Fin r → ℂ),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (N.principal γ ν) ∧
      (∀ i, (splitCoordinate ν i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (b₀) ψ =
        Finset.univ.val.map (fun i ↦ |(splitCoordinate ν i).re|) := by
  obtain ⟨ν, hselected, hν⟩ := h41 Y μ hμ δ hY hlow hδ hzero γ hγ hdim hocc
  letI : Nontrivial Y.obj.V := hY.1
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.obj.V)
  have he : (originalLowestPositiveCartan r μ hμ).centralCharacter ψ =
      (originalLowestPositiveCartan r μ hμ).centralCharacter (parameterWeight ν) := by
    ext z
    exact smul_left_injective ℂ hv ((hψ z v).symm.trans (hν z v))
  obtain ⟨hνreal, hspectrum⟩ := originalNative_centralCharacter_real_absoluteSpectrum
    r μ hμ (parameterWeight ν) ψ he.symm hreal
  refine ⟨ν, hselected, ?_, hspectrum.symm.trans ?_⟩
  · simpa only [parameterWeight_coordinates] using hνreal
  · unfold coordinateAbsoluteRealSpectrum
    congr 1
    funext i
    rw [parameterWeight_coordinates]

end ZeroFinePrincipalData

end ZeroFinePrincipal

end ClassicalFPP.OrdinaryInduction
