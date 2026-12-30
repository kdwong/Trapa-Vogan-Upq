import SharedGK.Modules.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Hom
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import ClassicalFPP.InfinitesimalCharacter
import ClassicalFPP.FirstLevel
import ClassicalFPP.RationalLieAction
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
import ClassicalFPP.RetainedLieResults

noncomputable section

open LieAlgebra LieModule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V]

local notation "A" => ℂ ⊗[ℝ] A₀

/-- A finite-dimensional irreducible rational compact representation. -/
structure CompactType (A₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀] where
  dim : ℕ
  action : RationalRepresentation A₀ (Fin dim → ℂ)
  simple :
    letI := action
    Nontrivial (Fin dim → ℂ) ∧
      ∀ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) (Fin dim → ℂ), S = ⊥ ∨ S = ⊤

namespace CompactType

variable (τ : CompactType A₀) (ρ : RationalRepresentation A₀ V)

def Occurs : Prop :=
  letI := τ.action
  letI := ρ
  ∃ f : TauCeti.Comodule.Hom ℂ A (Fin τ.dim → ℂ) V, f.toLinearMap ≠ 0

/-- The sum of the images of all rational intertwining maps. -/
def isotypic : Submodule ℂ V :=
  letI := τ.action
  letI := ρ
  ⨆ f : TauCeti.Comodule.Hom ℂ A (Fin τ.dim → ℂ) V, LinearMap.range f.toLinearMap

/-- A compact type that does not occur contributes the zero subspace. -/
theorem isotypic_eq_bot_of_absent (h : ¬ τ.Occurs ρ) : τ.isotypic ρ = ⊥ := by
  let _ := τ.action
  let _ := ρ
  unfold isotypic
  refine eq_bot_iff.mpr (iSup_le fun f ↦ ?_)
  have hf : f.toLinearMap = 0 := by
    by_contra hf
    exact h ⟨f, hf⟩
  simp [hf]

end CompactType

/-- The compact Cartan and positive roots, the form on its weights used in
the Vogan norm, and the restriction of the adjoint coaction to `𝔭`. -/
structure CompactWeightData (P : CartanPair A₀ g₀) where
  h : LieSubalgebra ℂ P.k
  [isCartan : h.IsCartanSubalgebra]
  positiveElement : h
  regular : ∀ α : h.root, (α.1 positiveElement).re ≠ 0
  coroot : h.root → h
  coroot_normalized : ∀ α : h.root, α.1 (coroot α) = 2
  coroot_bracket : ∀ α : h.root, ∃ (x : rootSpace h (α.1 : h → ℂ))
    (y : rootSpace h (fun T ↦ - α.1 T)), ⁅(x : P.k), (y : P.k)⁆ = (coroot α : P.k)
  weightForm : LinearMap.BilinForm ℝ (Module.Dual ℂ h)
  symmetric : weightForm.IsSymm
  positive : ∀ μ, μ ≠ 0 → 0 < weightForm μ μ
  reflection_invariant : ∀ (α : h.root) (μ ν : Module.Dual ℂ h),
    weightForm (μ - μ (coroot α) • α.1.toLinear) (ν - ν (coroot α) • α.1.toLinear) =
      weightForm μ ν
  noncompact :
    letI := P.adjoint
    TauCeti.Subcomodule ℂ A (ℂ ⊗[ℝ] g₀)
  noncompact_carrier :
    letI := P.adjoint
    noncompact.toSubmodule = P.p

attribute [instance] CompactWeightData.isCartan

namespace CompactWeightData

variable {P : CartanPair A₀ g₀} (D : CompactWeightData P)

open scoped Classical in
/-- Half the sum of the positive compact roots. -/
def rho : Module.Dual ℂ D.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re), α.1.toLinear

def cost (μ : Module.Dual ℂ D.h) : ℝ :=
  D.weightForm (μ + 2 • D.rho) (μ + 2 • D.rho)

private def compactLieInclusion (P : CartanPair A₀ g₀) : P.k →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ A :=
  (LieEquiv.ofInjective P.inclusion P.injective_inclusion).symm.toLieHom.comp
    (LieEquiv.ofEq P.k P.inclusion.range (congrArg SetLike.coe P.range_eq_fixed.symm)).toLieHom

/-- A highest weight is witnessed by a nonzero vector of that weight
annihilated by the chosen positive compact root spaces. -/
def IsHighestWeight (τ : CompactType A₀) (μ : Module.Dual ℂ D.h) : Prop :=
  letI := τ.action
  let action (Y : P.k) := TauCeti.Comodule.coactComponent
    (M := Fin τ.dim → ℂ) (tangentFunctional A (compactLieInclusion P Y))
  ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
    (∀ T : D.h, action T v = μ T • v) ∧
    ∀ Y : positiveRootSubalgebra D.h D.positiveElement, action Y v = 0

/-- Every rational compact type has a highest weight for the specified positive roots. -/
theorem exists_highestWeight (τ : CompactType A₀) : ∃ μ, D.IsHighestWeight τ μ := by
  let _ := τ.action
  let : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  let f := (RationalComodule.lieAction (B := A) (Fin τ.dim → ℂ)).comp (compactLieInclusion P)
  let _ := LieRingModule.compLieHom (Fin τ.dim → ℂ) f
  let _ := LieModule.compLieHom (Fin τ.dim → ℂ) f
  obtain ⟨μ, v, hv⟩ := exists_highestWeightVector_positiveRootSubalgebra
    (V := Fin τ.dim → ℂ) D.h D.positiveElement
  refine ⟨μ, v, hv.1, ?_, ?_⟩
  · exact (LieModule.mem_weightSpace _ _).mp hv.2.1
  · intro Y
    exact hv.2.2 Y.val Y.property

/-- All minimizers are retained, including ties. -/
def IsLowest (ρ : RationalRepresentation A₀ V) (τ : CompactType A₀) : Prop :=
  τ.Occurs ρ ∧ ∃ μ, D.IsHighestWeight τ μ ∧
    ∀ (σ : CompactType A₀) ν, σ.Occurs ρ → D.IsHighestWeight σ ν → D.cost μ ≤ D.cost ν

def IsNeighbor (τ σ : CompactType A₀) : Prop :=
  letI := P.adjoint
  letI := τ.action
  letI := D.noncompact.instComodule
  σ.Occurs (TauCeti.Comodule.tensor ℂ A (Fin τ.dim → ℂ) D.noncompact)

end CompactWeightData

namespace PositiveCartan.DominantRealParameter

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C : PositiveCartan g} (Λ : C.DominantRealParameter)

def InFPP : Prop := ∀ α ∈ C.simpleRoots, Λ.pairCoroot α ≤ 1

def OutsideFPP : Prop := ∃ α ∈ C.simpleRoots, 1 < Λ.pairCoroot α

theorem outsideFPP_iff : Λ.OutsideFPP ↔ ¬ Λ.InFPP := by
  classical
  simp only [OutsideFPP, InFPP, not_forall, not_le, exists_prop]

end PositiveCartan.DominantRealParameter

end ClassicalFPP
