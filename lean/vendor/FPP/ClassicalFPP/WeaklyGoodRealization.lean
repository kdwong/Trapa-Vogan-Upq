import SharedGK.Modules.Subpairs
import ClassicalFPP.AlgebraicCohomology
import ClassicalFPP.InfinitesimalCharacter
import ClassicalFPP.WeaklyGoodRange
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import Mathlib.LinearAlgebra.Trace

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g w

variable {A₀ : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private abbrev rootSpaceAt (C : PositiveCartan 𝔤) (α : C.h.root) :=
  rootSpace C.h (α.1 : C.h → ℂ)

private def stabilizerIdeal (P : CartanPair A₀ g₀) (H : 𝔤) : Ideal A :=
  Ideal.span (Set.range fun f : Module.Dual ℂ 𝔤 ↦
    TensorProduct.lid ℂ A (f.rTensor A (P.adjoint.coact H - H ⊗ₜ[ℂ] (1 : A))))

variable {B : Type a} [CommRing B] [HopfAlgebra ℂ B]

/-- A proper theta-stable parabolic with its real Levi, presented by a grading
element in the imaginary compact Cartan. The compact Levi is the algebraic
stabilizer of that element, given by its coordinate quotient. -/
structure ProperThetaStableParabolic (P : CartanPair A₀ g₀) (B : Type a)
    [CommRing B] [HopfAlgebra ℂ B] where
  C : PositiveCartan 𝔤
  grading : C.h
  imaginary_compact : ∃ T : P.kReal, (grading : 𝔤) = Complex.I ⊗ₜ[ℝ] (T : g₀)
  grading_real : ∀ α : C.h.root, (α.1 grading).im = 0
  adapted : ∀ α : C.h.root, C.rootBase.IsPos α → 0 ≤ (α.1 grading).re
  q : LieSubalgebra ℂ 𝔤
  l : LieSubalgebra ℂ 𝔤
  parabolic_space : q.toSubmodule =
    C.h.toSubmodule ⊔ ⨆ α : C.h.root, ⨆ (_ : 0 ≤ (α.1 grading).re),
      (rootSpaceAt C α).toSubmodule
  levi_space : l.toSubmodule =
    C.h.toSubmodule ⊔ ⨆ α : C.h.root, ⨆ (_ : (α.1 grading).re = 0),
      (rootSpaceAt C α).toSubmodule
  proper : q ≠ ⊤
  theta_stable : ∀ Y : 𝔤, (P.theta.toLinearMap.baseChange ℂ Y ∈ q) ↔ Y ∈ q
  cartan_le_levi : C.h ≤ l
  levi_le_parabolic : l ≤ q
  projection : q →ₗ⁅ℂ⁆ l
  projection_levis : ∀ T : l, projection (LieSubalgebra.inclusion levi_le_parabolic T) = T
  projection_kernel : ∀ Y : q, projection Y = 0 ↔
    (Y : 𝔤) ∈ positiveRootSubalgebra C.h grading
  restriction : A →ₐc[ℂ] B
  restriction_surjective : Function.Surjective restriction
  restriction_kernel : RingHom.ker restriction.toAlgHom.toRingHom = stabilizerIdeal P grading
  compactInclusion : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ A
  compact_differential : ∀ D,
    tangentFunctional A (compactInclusion D) =
      (tangentFunctional B D).comp restriction.toCoalgHom.toLinearMap
  ambientPair : GKCoordinates B 𝔤
  parabolicPair : GKCoordinates B q
  leviPair : GKCoordinates B l
  ambient_inclusion : ambientPair.inclusion = P.inclusion.comp compactInclusion
  ambient_adjoint :
    letI := P.adjoint
    ambientPair.adjoint = TauCeti.Comodule.Corestrict restriction.toCoalgHom
  parabolic_inclusion : q.incl.comp parabolicPair.inclusion = ambientPair.inclusion
  levi_inclusion : l.incl.comp leviPair.inclusion = ambientPair.inclusion
  parabolic_adjoint : (TensorProduct.map q.incl.toLinearMap LinearMap.id).comp
    parabolicPair.adjoint.coact = ambientPair.adjoint.coact.comp q.incl.toLinearMap
  levi_adjoint : (TensorProduct.map l.incl.toLinearMap LinearMap.id).comp
    leviPair.adjoint.coact = ambientPair.adjoint.coact.comp l.incl.toLinearMap
  radicalCoaction : TauCeti.Comodule ℂ B (positiveRootSubalgebra C.h grading)
  radical_adjoint :
    let i := (positiveRootSubalgebra C.h grading).incl.toLinearMap
    (TensorProduct.map i LinearMap.id).comp radicalCoaction.coact = ambientPair.adjoint.coact.comp i
  radicalAction : q →ₗ⁅ℂ⁆ Module.End ℂ (positiveRootSubalgebra C.h grading)
  radical_lie : ∀ Y v, ((radicalAction Y v : positiveRootSubalgebra C.h grading) : 𝔤) =
    ⁅(Y : 𝔤), (v : 𝔤)⁆

namespace ProperThetaStableParabolic

variable {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The algebraic compact Levi acts on both stable Lie subalgebras. -/
instance leviPresentation [R : Q.ambientPair.Presentation] : Q.leviPair.Presentation :=
  R.subalgebra Q.leviPair Q.levi_inclusion Q.levi_adjoint

instance parabolicPresentation [R : Q.ambientPair.Presentation] : Q.parabolicPair.Presentation :=
  R.subalgebra Q.parabolicPair Q.parabolic_inclusion Q.parabolic_adjoint

abbrev u := positiveRootSubalgebra Q.C.h Q.grading

abbrev RadicalRoot := {α : Q.C.h.root // 0 < (α.1 Q.grading).re}

/-- If the ambient compact group fixes the grading vector, restriction
to the compact Levi is an isomorphism of coordinate algebras. -/
theorem restriction_injective_of_grading_fixed
    (h : P.adjoint.coact (Q.grading : 𝔤) =
      (Q.grading : 𝔤) ⊗ₜ[ℂ] (1 : A)) :
    Function.Injective Q.restriction := by
  change Function.Injective Q.restriction.toAlgHom.toRingHom
  rw [RingHom.injective_iff_ker_eq_bot, Q.restriction_kernel]
  apply le_antisymm _ bot_le
  apply Ideal.span_le.mpr
  rintro _ ⟨f, rfl⟩
  simp only [h, sub_self, map_zero]
  exact Ideal.zero_mem _

def degree : ℕ := Module.finrank ℂ (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤)

open scoped Classical in
def rhoU : Module.Dual ℂ Q.C.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : Q.C.h.root ↦ 0 < (α.1 Q.grading).re), Q.C.rootSystem.root α

open scoped Classical in
def rhoL : Module.Dual ℂ Q.C.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : Q.C.h.root ↦ Q.C.rootBase.IsPos α ∧ (α.1 Q.grading).re = 0),
    Q.C.rootSystem.root α

def shiftedPairing (lam : Module.Dual ℂ Q.C.h) (β : Q.RadicalRoot) : ℝ :=
  ((lam + Q.rhoU) (Q.C.rootSystem.coroot β.val)).re

private def cartanCharacter (lam : Module.Dual ℂ Q.C.h) : Q.C.h →ₗ⁅ℂ⁆ ℂ :=
  { (lam + Q.rhoL) with
    map_lie' := by
      intro X Y
      change (lam + Q.rhoL) ⁅X, Y⁆ = ⁅(lam + Q.rhoL) X, (lam + Q.rhoL) Y⁆
      rw [LieModule.IsTrivial.trivial, map_zero]
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

variable [Q.ambientPair.Presentation]

/-- The normalized Levi parameter, including its central coordinate.
The opposite Cartan projection is characterized by the positive-root
PBW congruence in the Levi enveloping algebra. -/
def HasLeviInfinitesimalCharacter (Z : Representations.{w} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) : Prop :=
  let U := UniversalEnvelopingAlgebra ℂ Q.l
  let i : UniversalEnvelopingAlgebra ℂ Q.C.h →ₐ[ℂ] U :=
    UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp (LieSubalgebra.inclusion Q.cartan_le_levi))
  let nPlus := (positiveRootSubalgebra Q.C.h Q.C.positiveElement).comap Q.l.incl
  ∃ p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ Q.C.h,
    (∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ Submodule.span ℂ
      {t : U | ∃ (Y : nPlus) (v : U), t = UniversalEnvelopingAlgebra.ι ℂ (Y : Q.l) * v}) ∧
    HasInfinitesimalCharacter Z.action ((UniversalEnvelopingAlgebra.lift ℂ (Q.cartanCharacter lam)).comp p)

omit [Q.ambientPair.Presentation] in
/-- The character of the determinant line of the nilradical. -/
def determinantCharacter : B := by
  classical
  let _ := Q.radicalCoaction
  exact Matrix.det (TauCeti.Comodule.coefficientMatrix (C := B) (Module.finBasis ℂ Q.u))

omit [Q.ambientPair.Presentation] in
theorem determinantCharacter_groupLike : IsGroupLikeElem ℂ Q.determinantCharacter := by
  classical
  let _ := Q.radicalCoaction
  exact TauCeti.Comodule.isGroupLikeElem_det_coefficientMatrix (Module.finBasis ℂ Q.u)

/-- Inflation to the parabolic and twisting by its nilradical determinant.
The differential of the determinant is the trace of the radical action. -/
def IsNormalizedInflation (Z : Representations.{w} Q.leviPair)
    (Zsharp : Representations.{w} Q.parabolicPair) : Prop :=
  ∃ e : Z.V ≃ₗ[ℂ] Zsharp.V,
    (∀ Y v, Zsharp.action Y (e v) =
      e (Z.action (Q.projection Y) v + LinearMap.trace ℂ Q.u (Q.radicalAction Y) • v)) ∧
    Zsharp.coact.comp e.toLinearMap =
      (TensorProduct.map e.toLinearMap
        ((LinearMap.mul ℂ B).flip Q.determinantCharacter)).comp Z.coact

/-- Normalized cohomological induction in degree `j`. The definition
requires the right adjoints and the derived complex on the actual modules. -/
def IsCohomologicallyInduced [P.pairCoordinates.Presentation] (j : ℕ) (Z : Representations.{w} Q.leviPair)
    (X : Representations.{w} P.pairCoordinates) : Prop :=
  ∃ (Zsharp : Representations.{w} Q.parabolicPair) (M : Representations.{w} Q.ambientPair),
    Q.IsNormalizedInflation Z Zsharp ∧
      Representations.IsCoinduced Q.q.incl Zsharp M ∧
      Representations.IsDerivedZuckerman Q.restriction.toCoalgHom.toLinearMap j M X

end ProperThetaStableParabolic

end ClassicalFPP
