import ClassicalFPP.RationalFirstLevel
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.ParabolicCoordinateConjugation
import ClassicalFPP.WeaklyGoodRealization

/-! The compact Cartan and the restricted weights in Theorem 2.3. -/

noncomputable section

open CategoryTheory LieAlgebra Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP

open RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- A finite-dimensional simple rational type of the compact Levi. -/
structure LeviCompactType (B : Type u) [CommRing B] [HopfAlgebra ℂ B] where
  dim : ℕ
  action : TauCeti.Comodule ℂ B (Fin dim → ℂ)
  simple :
    letI := action
    Nontrivial (Fin dim → ℂ) ∧
      ∀ S : TauCeti.Subcomodule ℂ B (Fin dim → ℂ), S = ⊥ ∨ S = ⊤

namespace LeviCompactType

variable (τ : LeviCompactType B) {W : Type u} [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ B W)

def Occurs : Prop :=
  letI := τ.action
  letI := c
  ∃ f : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) W, f.toLinearMap ≠ 0

def isotypic : Submodule ℂ W :=
  letI := τ.action
  letI := c
  ⨆ f : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) W, LinearMap.range f.toLinearMap

end LeviCompactType

/-- The compact Cartan in the chosen full Cartan and in the compact Levi.
The inclusion and tangent map identify actual Lie algebra elements.
The full positive roots restrict to the chosen positive roots on the
compact Cartan, where the half-sum retains restricted-root multiplicities. -/
structure BottomLayerCartan (D : CompactWeightData P)
    (Q : ProperThetaStableParabolic P B) where
  ambientPoints : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)
  leviPoints : AlgebraicPointsSeparate B
  ambientConnected : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1
  leviConnected : ∀ e : B, e * e = e → e = 0 ∨ e = 1
  realAdjoint : P.AdjointDefinedOverReal
  includeCompact : D.h →ₗ[ℂ] Q.C.h
  include_eq : ∀ T, (includeCompact T : 𝔤) = ((T : P.k) : 𝔤)
  projectCompact : Q.C.h →ₗ[ℂ] D.h
  project_eq : ∀ T, ((projectCompact T : P.k) : 𝔤) =
    (1 / 2 : ℂ) • ((T : 𝔤) + P.theta.toLinearMap.baseChange ℂ (T : 𝔤))
  tangent : D.h →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B
  tangent_eq : ∀ T, (Q.leviPair.inclusion (tangent T) : 𝔤) = ((T : P.k) : 𝔤)
  compactGrading : D.h
  grading_eq : includeCompact compactGrading = Q.grading
  positiveElement : D.h
  regular : ∀ α : Q.C.h.root, (Q.C.rootSystem.root α).comp includeCompact ≠ 0 →
    (α.1 (includeCompact positiveElement)).re ≠ 0
  positive_full : ∀ α : Q.C.h.root, (Q.C.rootSystem.root α).comp includeCompact ≠ 0 →
    (Q.C.rootBase.IsPos α ↔ 0 < (α.1 (includeCompact positiveElement)).re)
  positive_compact : ∀ α : D.h.root,
    (0 < (α.1 positiveElement).re ↔ 0 < (α.1 D.positiveElement).re)
  form : Q.C.rootSystem.InvariantForm
  form_agrees : ∀ μ ν : Module.Dual ℂ D.h,
    (∀ T : D.h, ∀ Y : P.kReal,
      ((T : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ T).im = 0) →
    (∀ T : D.h, ∀ Y : P.kReal,
      ((T : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (ν T).im = 0) →
    D.weightForm μ ν = (form.form (μ.comp projectCompact) (ν.comp projectCompact)).re

namespace BottomLayerCartan

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

abbrev Weight (_C : BottomLayerCartan D Q) := Module.Dual ℂ D.h

def root (α : Q.C.h.root) : C.Weight := (Q.C.rootSystem.root α).comp C.includeCompact

def IsRealWeight (μ : C.Weight) : Prop :=
  ∀ T : D.h, ∀ Y : P.kReal,
    ((T : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ T).im = 0

def Dominant (roots : Q.C.h.root → Prop) (μ : C.Weight) : Prop :=
  C.IsRealWeight μ ∧ ∀ α, roots α → Q.C.rootBase.IsPos α → 0 ≤ D.weightForm μ (C.root α)

def IsProjection (roots : Q.C.h.root → Prop) (ν target : C.Weight) : Prop :=
  C.Dominant roots target ∧
    ∀ η, C.Dominant roots η → D.weightForm (ν - target) (ν - target) ≤ D.weightForm (ν - η) (ν - η)

/-- Half the sum of the positive restricted roots, counted with multiplicity. -/
def rho (roots : Q.C.h.root → Prop) : C.Weight :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α ↦ roots α ∧ Q.C.rootBase.IsPos α), C.root α

def IsLambdaA (μ lambdaA : C.Weight) : Prop :=
  C.Dominant (fun _ ↦ True) (μ + 2 • D.rho) ∧
    C.IsProjection (fun _ ↦ True) (μ + 2 • D.rho - C.rho (fun _ ↦ True)) lambdaA

/-- Inclusion of the parabolic defined by `lambdaA` in `Q.q`, root by root. -/
def ContainsLambdaAParabolic (lambdaA : C.Weight) : Prop :=
  ∀ α : Q.C.h.root, 0 ≤ D.weightForm lambdaA (C.root α) → 0 ≤ (α.1 Q.grading).re

def compactDominant (μ : C.Weight) : Prop :=
  C.IsRealWeight μ ∧ ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
    0 ≤ (μ (D.coroot α)).re

def leviRhoCompact : C.Weight :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : D.h.root ↦
    0 < (α.1 D.positiveElement).re ∧ α.1 C.compactGrading = 0), α.1.toLinear

def IsLeviLambdaA (ξ target : C.Weight) : Prop :=
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  C.Dominant roots (ξ + 2 • C.leviRhoCompact) ∧
    C.IsProjection roots (ξ + 2 • C.leviRhoCompact - C.rho roots) target

end BottomLayerCartan
end ClassicalFPP
