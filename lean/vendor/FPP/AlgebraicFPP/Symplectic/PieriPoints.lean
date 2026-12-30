import ClassicalFPP.SectionFourLemma47DiagonalConjugation
import ClassicalFPP.SectionFourCompactPointSeparation
import ClassicalFPP.SectionFourCentralCompactDifferential
import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.UnitaryMatrixCoordinates
import SharedGK.RationalRepresentations.SeparatingPoints

/-! The defining and dual compact actions in native general linear coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open TauCeti.GeneralLinear Matrix

variable {n : ℕ}

abbrev act {W : Type*} [AddCommGroup W] [Module ℂ W] (c : RationalRepresentation A[n] W)
    (g : G[n]) := atPoint (lemma47NativePointOfMatrix n g).ofConv c

theorem points_separate (m : ℕ) :
    SeparatingPointFamily fun g ↦ (lemma47NativePointOfMatrixHom m g).ofConv := by
  intro x y h
  apply compactCoordinateAlgebraicPointsSeparate m
  intro p
  let g := (originalNativeSymplecticMatrixCoordinates m).points (toConv p)
  have he : lemma47NativePointOfMatrixHom m g = toConv p :=
    lemma47NativePoint_injective m (lemma47NativePointOfMatrix_apply m g)
  have hg : (lemma47NativePointOfMatrixHom m g).ofConv x =
      (lemma47NativePointOfMatrixHom m g).ofConv y := h g
  rw [he] at hg
  exact hg

theorem point_entry (g : G[n]) (i j : Fin n) :
    (lemma47NativePointOfMatrix n g).ofConv
      (lemma47NativeCompactHopfEquiv n (genericMatrix ℂ n i j)) = g.val i j :=
  congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j)
    ((lemma47NativeCompactHopfEquiv_atPoint n (lemma47NativePointOfMatrix n g)).trans
      (congrArg Units.val (lemma47NativePointOfMatrix_apply n g)))

@[simp] theorem act_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation A[n] W) (v : W) : act c 1 v = v := by
  change atPoint (lemma47NativePointOfMatrixHom n 1).ofConv c v = v
  rw [map_one, atPoint_convOne]

theorem act_defining (g : G[n]) (v : V[n]) :
    act (centralNativeCompactDefining n) g v = g.val.mulVec v := by
  let k := lemma47NativePointOfMatrix n g
  change LinearMap.tensorComponent k.ofConv.toLinearMap
    ((centralNativeCompactDefining n).coact v) = _
  rw [centralNativeCompactDefining_component, ← centralNativeCompactCoordinateMatrix]
  have he : ((genericMatrix ℂ n).map (centralNativeCompactCoordinateEquiv n)).map
      k.ofConv.toLinearMap = g.val := Matrix.ext (point_entry g)
  rw [he]
  rfl

def dualDefining (m : ℕ) : RationalRepresentation A[m] (Module.Dual ℂ V[m]) :=
  finiteDual (centralNativeCompactDefining m) (compactCoordinateAlgebraicPointsSeparate m)

theorem act_dual (g : G[n]) (f : Module.Dual ℂ V[n]) (v : V[n]) :
    act (dualDefining n) g f v = f ((g⁻¹).val.mulVec v) := by
  change atPoint (lemma47NativePointOfMatrixHom n g).ofConv
    (finiteDual (centralNativeCompactDefining n) (compactCoordinateAlgebraicPointsSeparate n)) f v = _
  rw [finiteDual_atPoint, ← map_inv]
  exact congrArg f (act_defining g⁻¹ v)

theorem differential_defining (X : Matrix (Fin n) (Fin n) ℂ) (v : V[n]) :
    originalCompactMatrixAction n (centralNativeCompactDefining n) X v = X.mulVec v := by
  rw [centralNativeCompactDefining_matrixAction]
  rfl

theorem differential_dual (X : Matrix (Fin n) (Fin n) ℂ) (f : Module.Dual ℂ V[n])
    (v : V[n]) :
    originalCompactMatrixAction n (dualDefining n) X f v = -f (X.mulVec v) := by
  rw [← differential_defining]
  exact finiteDual_differential (centralNativeCompactDefining n)
    (compactCoordinateAlgebraicPointsSeparate n)
    (originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm X)) f v

/-- Highest vectors for a single general linear group. -/
def RowHighest (τ : CompactType A[n]) (a : Fin n → ℤ) : Prop :=
  ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
    (∀ (g : G[n]) (t : Fin n → ℂˣ), g.val = diagonal (fun i ↦ (t i : ℂ)) →
      act τ.action g v = (∏ i, (t i : ℂ) ^ a i) • v) ∧
    ∀ g : G[n], UnitaryCompactCoordinates.IsUpperUnipotent g → act τ.action g v = v

end ClassicalFPP.UnitaryPieri
