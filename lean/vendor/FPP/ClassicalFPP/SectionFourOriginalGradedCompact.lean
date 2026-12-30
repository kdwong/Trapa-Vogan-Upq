import SharedGK.Modules.Structure
import ClassicalFPP.SectionFourOriginalCompactStabilizer
import ClassicalFPP.SectionFourOriginalParabolicGeometry
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.RationalCoinduction
import ClassicalFPP.RationalComoduleExact
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "h" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ h

variable (c : Fin n → ℝ)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "PLevi" => originalCompactLeviAmbientPair n c
local notation "H" => originalNativeParameterElement n c

/-- The original adjoint module restricted to the actual compact Levi. -/
abbrev originalCompactLeviAdjointModule : Representations PLevi :=
  Representations.restrictCompact (originalCompactLeviRestriction n c)
    (Representations.adjointModule (P).pairCoordinates (P).preservesBracket
      (P).adjoint_differential)

local notation "d" => (PLevi).adjoint.coact

set_option backward.isDefEq.respectTransparency false in
theorem originalCompactLeviAdjoint_bracket (x y : g) :
    d ⁅x, y⁆ =
      (TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap).rTensor B
        (tensorCombine (d x ⊗ₜ[ℂ] d y)) := by
  exact (inferInstance : (PLevi).Presentation).preservesBracket x y

/-- The actual compact tangent inclusion takes values in the original Levi. -/
theorem originalCompactLevi_inclusion_mem_gradedLevi (D : AlgebraicGroupLieAlgebra ℂ B) :
    (PLevi).inclusion D ∈ originalGradedLevi n c := by
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hd := ((inferInstance : (PLevi).Presentation).adjoint_differential D H).symm
  change ⁅(PLevi).inclusion D, H⁆ =
    LinearMap.tensorComponent (tangentFunctional B D) (d H) at hd
  rw [originalCompactLeviAdjoint_fixes_grading, LinearMap.tensorComponent_tmul,
    h1, zero_smul] at hd
  apply (originalNativeParameterElement_centralizer n c _).mp
  calc
    ⁅H, (PLevi).inclusion D⁆ = -⁅(PLevi).inclusion D, H⁆ :=
      (lie_skew H ((PLevi).inclusion D)).symm
    _ = 0 := by rw [hd, neg_zero]

abbrev originalCompactGradingAction : Module.End ℂ g :=
  LieAlgebra.ad ℂ g H

theorem originalCompactLevi_gradingAction (x : g) :
    d (originalCompactGradingAction n c x) =
      (originalCompactGradingAction n c).rTensor B (d x) := by
  change d ⁅H, x⁆ = _
  rw [originalCompactLeviAdjoint_bracket, originalCompactLeviAdjoint_fixes_grading]
  generalize d x = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y b =>
    simp only [tensorCombine_tmul_tmul, one_mul, LinearMap.rTensor_tmul]
    rfl
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

def originalCompactGradingEigenspace (z : ℂ) :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (PLevi).adjoint
  let f : Hom ℂ B g g :=
    ⟨originalCompactGradingAction n c - z • LinearMap.id, by
      apply LinearMap.ext
      intro x
      let T : Module.End ℂ g := originalCompactGradingAction n c - z • LinearMap.id
      change T.rTensor B (d x) = d (T x)
      dsimp only [T]
      rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul]
      exact congrArg (fun w : g ⊗[ℂ] B ↦ w - z • d x)
        (originalCompactLevi_gradingAction n c x).symm⟩
  exact RationalComodule.kernel f

theorem originalCompactGradingEigenspace_toSubmodule (z : ℂ) :
    letI := (PLevi).adjoint
    (originalCompactGradingEigenspace n c z).toSubmodule =
      (originalCompactGradingAction n c).eigenspace z := by
  letI := (PLevi).adjoint
  change LinearMap.ker (originalCompactGradingAction n c - z • LinearMap.id) = _
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

abbrev originalGradingPart (S : Set ℂ) : Submodule ℂ g :=
  ⨆ z ∈ S, (originalCompactGradingAction n c).eigenspace z

def originalCompactGradingPart (S : Set ℂ) :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B g :=
  letI := (PLevi).adjoint
  ⨆ z ∈ S, originalCompactGradingEigenspace n c z

theorem originalCompactGradingPart_toSubmodule (S : Set ℂ) :
    letI := (PLevi).adjoint
    (originalCompactGradingPart n c S).toSubmodule = originalGradingPart n c S := by
  letI := (PLevi).adjoint
  change (⨆ z ∈ S, originalCompactGradingEigenspace n c z).toSubmodule = _
  simp only [TauCeti.Subcomodule.iSup_toSubmodule]
  change (⨆ z ∈ S, (originalCompactGradingEigenspace n c z).toSubmodule) =
    ⨆ z ∈ S, (originalCompactGradingAction n c).eigenspace z
  apply iSup_congr
  intro z
  apply iSup_congr
  intro hz
  exact originalCompactGradingEigenspace_toSubmodule n c z

set_option backward.isDefEq.respectTransparency false in
theorem originalGradingEigenspace_eq (z : ℂ) :
    (originalCompactGradingAction n c).eigenspace z =
      ⨆ a : {a : W // a (originalNativeFullCartanParameter n c) = z},
        (rootSpace h (a.1 : h → ℂ)).toSubmodule := by
  let V (t : ℂ) := ⨆ a : {a : W // a (originalNativeFullCartanParameter n c) = t},
    (rootSpace h (a.1 : h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ (originalCompactGradingAction n c).eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    change ⁅H, x⁆ = t • x
    have he : ⁅H, x⁆ = a.1 (originalNativeFullCartanParameter n c) • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx (originalNativeFullCartanParameter n c)
    rw [he, a.property]
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have he := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ h g)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at he
    rw [← he]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : W //
        b (originalNativeFullCartanParameter n c) = a (originalNativeFullCartanParameter n c)} ↦
      (rootSpace h (b.1 : h → ℂ)).toSubmodule) ⟨a.toLinear, rfl⟩).trans
        (le_iSup V (a (originalNativeFullCartanParameter n c)))
  exact (congrFun (((originalCompactGradingAction n c).eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z).symm

theorem originalGradingPart_eq_rootSum (S : Set ℂ) :
    originalGradingPart n c S =
      ⨆ a : W, ⨆ (_ : a (originalNativeFullCartanParameter n c) ∈ S),
        (rootSpace h (a : h → ℂ)).toSubmodule := by
  simp only [originalGradingPart, originalGradingEigenspace_eq]
  apply le_antisymm
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun a ↦ ?_
    exact le_iSup_of_le a.1 (le_iSup_of_le (a.property.symm ▸ hz) le_rfl)
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    exact le_iSup_of_le (a (originalNativeFullCartanParameter n c)) (le_iSup_of_le ha
      (le_iSup (fun b : {b : W //
          b (originalNativeFullCartanParameter n c) = a (originalNativeFullCartanParameter n c)} ↦
        (rootSpace h (b.1 : h → ℂ)).toSubmodule) ⟨a, rfl⟩))

theorem originalGradedParabolic_eq_gradingPart :
    (originalGradedParabolic n c).toSubmodule =
      originalGradingPart n c {z | 0 ≤ z.re} := by
  rw [originalGradingPart_eq_rootSum]
  simp only [originalGradedParabolic, nonnegativeRootSubalgebra,
    LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq]

theorem originalGradedLevi_eq_gradingPart :
    (originalGradedLevi n c).toSubmodule =
      originalGradingPart n c {z | z.re = 0} := by
  rw [originalGradedLevi_zero_root_sum, originalGradingPart_eq_rootSum]
  rfl

theorem originalGradedRadical_eq_gradingPart :
    (originalGradedRadical n c).toSubmodule =
      originalGradingPart n c {z | 0 < z.re} := by
  rw [originalGradingPart_eq_rootSum]
  simp only [originalGradedRadical, positiveRootSubalgebra,
    LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq]

private def originalSubcomoduleOfGradingPart (l : LieSubalgebra ℂ g) (S : Set ℂ)
    (hl : l.toSubmodule = originalGradingPart n c S) :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (PLevi).adjoint
  let N := originalCompactGradingPart n c S
  have hN : N.toSubmodule = l.toSubmodule :=
    (originalCompactGradingPart_toSubmodule n c S).trans hl.symm
  refine TauCeti.Subcomodule.ofSubmodule l.toSubmodule ?_
  rw [← hN]
  intro x hx
  exact N.coact_mem hx

def originalGradedParabolicSubcomodule :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B g :=
  originalSubcomoduleOfGradingPart n c (originalGradedParabolic n c)
    {z | 0 ≤ z.re} (originalGradedParabolic_eq_gradingPart n c)

def originalGradedLeviSubcomodule :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B g :=
  originalSubcomoduleOfGradingPart n c (originalGradedLevi n c)
    {z | z.re = 0} (originalGradedLevi_eq_gradingPart n c)

def originalGradedRadicalSubcomodule :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B g :=
  originalSubcomoduleOfGradingPart n c (originalGradedRadical n c)
    {z | 0 < z.re} (originalGradedRadical_eq_gradingPart n c)

/-- The original rotation Levi with its actual compact stabilizer action. -/
def originalGradedLeviPair : GKCoordinates B (originalGradedLevi n c) where
  inclusion :=
    { toFun D := ⟨(PLevi).inclusion D, originalCompactLevi_inclusion_mem_gradedLevi n c D⟩
      map_add' D E := Subtype.ext ((PLevi).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((PLevi).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((PLevi).inclusion.map_lie D E) }
  adjoint :=
    letI := (PLevi).adjoint
    (originalGradedLeviSubcomodule n c).instComodule

/-- The original nonnegative parabolic with the same compact stabilizer. -/
def originalGradedParabolicPair : GKCoordinates B (originalGradedParabolic n c) where
  inclusion := (LieSubalgebra.inclusion (originalGradedLevi_le_parabolic n c)).comp
    (originalGradedLeviPair n c).inclusion
  adjoint :=
    letI := (PLevi).adjoint
    (originalGradedParabolicSubcomodule n c).instComodule

def originalGradedRadicalCoaction : TauCeti.Comodule ℂ B (originalGradedRadical n c) :=
  letI := (PLevi).adjoint
  (originalGradedRadicalSubcomodule n c).instComodule

theorem originalGradedLeviPair_inclusion :
    (originalGradedLevi n c).incl.comp (originalGradedLeviPair n c).inclusion =
      (PLevi).inclusion := rfl

theorem originalGradedParabolicPair_inclusion :
    (originalGradedParabolic n c).incl.comp (originalGradedParabolicPair n c).inclusion =
      (PLevi).inclusion := rfl

theorem originalGradedLeviPair_adjoint :
    ((originalGradedLevi n c).incl.toLinearMap.rTensor B).comp
        (originalGradedLeviPair n c).adjoint.coact =
      (PLevi).adjoint.coact.comp (originalGradedLevi n c).incl.toLinearMap :=
  letI := (PLevi).adjoint
  (originalGradedLeviSubcomodule n c).subtype.map_coact

theorem originalGradedParabolicPair_adjoint :
    ((originalGradedParabolic n c).incl.toLinearMap.rTensor B).comp
        (originalGradedParabolicPair n c).adjoint.coact =
      (PLevi).adjoint.coact.comp (originalGradedParabolic n c).incl.toLinearMap :=
  letI := (PLevi).adjoint
  (originalGradedParabolicSubcomodule n c).subtype.map_coact

theorem originalGradedRadicalCoaction_adjoint :
    ((originalGradedRadical n c).incl.toLinearMap.rTensor B).comp
        (originalGradedRadicalCoaction n c).coact =
      (PLevi).adjoint.coact.comp (originalGradedRadical n c).incl.toLinearMap :=
  letI := (PLevi).adjoint
  (originalGradedRadicalSubcomodule n c).subtype.map_coact

/-- The degree-zero and nonnegative Lie subalgebras are stable under
the same compact centralizer. Both pairs inherit its rational action. -/
instance (priority := 100) originalGradedLeviPresentation :
    (originalGradedLeviPair n c).Presentation :=
  (originalCompactLeviAmbientPresentation n c).subalgebra
    (originalGradedLeviPair n c) (originalGradedLeviPair_inclusion n c)
    (originalGradedLeviPair_adjoint n c)

instance (priority := 100) originalGradedParabolicPresentation :
    (originalGradedParabolicPair n c).Presentation :=
  (originalCompactLeviAmbientPresentation n c).subalgebra
    (originalGradedParabolicPair n c) (originalGradedParabolicPair_inclusion n c)
    (originalGradedParabolicPair_adjoint n c)

end ClassicalFPP.SectionFour
