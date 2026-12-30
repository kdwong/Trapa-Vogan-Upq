import ClassicalFPP.InflatedKernelMembership
import ClassicalFPP.InflatedKernel
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourOriginalGradedCompact
import ClassicalFPP.SectionFourOriginalNativeDefining

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem pairCoordinates_eq_of_fields {A g : Type*} [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] (P Q : GKCoordinates A g)
    (hi : P.inclusion = Q.inclusion) (hd : P.adjoint = Q.adjoint) :
    P = Q := by
  cases P
  cases Q
  cases hi
  cases hd
  rfl

section Restriction

variable {A g h : Type*} [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]

variable (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor A).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (X : Representations Q)

abbrev DefiningRestriction.LieActionAt (Y : g) : Prop :=
  (Representations.inflate p hp ha X).action Y = X.action (p Y)

private theorem lieRestrictionAt_eq (Y : g) : DefiningRestriction.LieActionAt p hp ha X Y := rfl

abbrev DefiningRestriction.CompactAction : Prop :=
  (Representations.inflate p hp ha X).coaction = X.coaction

private theorem compactRestriction_eq : DefiningRestriction.CompactAction p hp ha X :=
  Representations.inflate_coaction p hp ha X

end Restriction

variable (n : ℕ) (c : Fin n → ℝ)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => originalRotationLeviLie n c
local notation "hB" => compactLeviComplexAlgebraicPointsSeparate n c
local notation "PLevi" => originalGradedLeviPair n c

local instance : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
local instance : Module.Flat ℂ B := Module.Flat.of_free
local instance : TauCeti.Comodule ℂ B (originalCompactLeviDefiningGKModule n c).V :=
  (originalCompactLeviDefiningGKModule n c).coaction

/-- The Levi pair in the actual parabolic is the original rotation
centralizer pair used in the unitary factor formulas. -/
theorem originalGradedLeviPair_eq_rotation :
    (PLevi) = originalRotationLeviPair n c hB := by
  refine pairCoordinates_eq_of_fields (PLevi)
    (originalRotationLeviPair n c hB) ?_ ?_
  · apply LieHom.ext
    intro D
    apply Subtype.ext
    rfl
  · apply TauCeti.Comodule.ext
    apply LinearMap.ext
    intro Y
    apply Module.Flat.rTensor_preserves_injective_linearMap
      (L).incl.toLinearMap Subtype.val_injective
    exact (LinearMap.congr_fun (originalGradedLeviPair_adjoint n c) Y).trans
      (LinearMap.congr_fun (originalRotationLeviPair_adjoint n c hB) Y).symm

/-- The actual original defining representation restricted to the full
Levi pair in the parabolic. -/
abbrev originalContentLeviDefiningModule : Representations (PLevi) :=
  Representations.inflate
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c)

local notation "V" => (originalContentLeviDefiningModule n c).V
local notation "X" => originalContentLeviDefiningModule n c

theorem originalContentLeviDefining_action (Y : L) :
    DefiningRestriction.LieActionAt
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c) Y :=
  lieRestrictionAt_eq
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c) Y

theorem originalContentLeviDefining_coaction :
    DefiningRestriction.CompactAction
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c) :=
  compactRestriction_eq
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c)

theorem originalContentLeviEigenHom_intertwines (z : ℂ) :
    Representations.restrictionIntertwines
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c)
    (originalRotationEigenHom n c hB z).toLinearMap :=
  Representations.restriction_eigen
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c) (originalCompactRotation n c)
    (fun Z ↦ Z.property) z (originalRotationEigenHom n c hB z) rfl

def originalContentLeviEigenspace (z : ℂ) : (X).StableSubmodule :=
  Representations.inflatedKernel
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c)
    (originalRotationEigenHom n c hB z).toLinearMap
    (originalContentLeviEigenHom_intertwines n c z)

theorem mem_originalContentLeviEigenspace (z : ℂ) :
    Representations.IsRestrictedEigenspace
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c)
    (originalRotationEigenHom n c hB z).toLinearMap
    (originalContentLeviEigenHom_intertwines n c z)
    (originalCompactRotation n c) z :=
  Representations.isRestrictedEigenspace_of_sub
    (P := PLevi) (Q := originalCompactLeviAmbientPair n c)
    (L).incl (originalGradedLeviPair_inclusion n c) (originalGradedLeviPair_adjoint n c)
    (originalCompactLeviDefiningGKModule n c)
    (originalRotationEigenHom n c hB z).toLinearMap
    (originalContentLeviEigenHom_intertwines n c z)
    (originalCompactRotation n c) z rfl

abbrev originalContentLeviEigenModule (z : ℂ) : Representations (PLevi) :=
  (originalContentLeviEigenspace n c z).asGK

instance originalContentLeviEigenModule_finite (z : ℂ) :
    FiniteDimensional ℂ (originalContentLeviEigenModule n c z).V := by
  change FiniteDimensional ℂ (LinearMap.ker (originalRotationEigenHom n c hB z).toLinearMap)
  infer_instance

/-- The native positive defining module at a real content is the dual
of the corresponding original positive-rotation eigenspace, inside
the full actual Levi. -/
abbrev originalContentLeviNativeModule (a : ℝ) : Representations (PLevi) :=
  Representations.finiteDualModule hB (originalContentLeviEigenModule n c ((a : ℂ) * Complex.I))

instance originalContentLeviNativeModule_finite (a : ℝ) :
    FiniteDimensional ℂ (originalContentLeviNativeModule n c a).V :=
  inferInstanceAs (FiniteDimensional ℂ
    (Module.Dual ℂ (originalContentLeviEigenModule n c ((a : ℂ) * Complex.I)).V))

def originalContentLeviGrading : L :=
  ⟨originalNativeParameterElement n c,
    (originalNativeParameterElement_centralizer n c _).mp (by simp)⟩

theorem originalContentLeviEigenModule_grading (a : ℝ) :
    (originalContentLeviEigenModule n c ((a : ℂ) * Complex.I)).action
        (originalContentLeviGrading n c) =
      (-(a : ℂ)) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  let v₀ : Fin n ⊕ Fin n → ℂ := v.val
  change (symplecticComplexification (originalNativeParameterElement n c)).val *ᵥ v₀ =
    (-(a : ℂ)) • v₀
  rw [originalNativeParameterElement_matrix, Matrix.smul_mulVec]
  change Complex.I • originalCompactRotation n c v₀ = _
  have hv := (mem_originalContentLeviEigenspace n c ((a : ℂ) * Complex.I) v₀).mp v.property
  rw [hv]
  have hs : Complex.I * ((a : ℂ) * Complex.I) = -(a : ℂ) := by
    calc
      _ = (Complex.I * Complex.I) * (a : ℂ) := by ring
      _ = _ := by rw [← pow_two, Complex.I_sq, neg_one_mul]
  exact (smul_smul Complex.I ((a : ℂ) * Complex.I) v₀).trans
    (congrArg (fun z : ℂ ↦ z • v₀) hs)

theorem originalContentLeviNativeModule_grading (a : ℝ) :
    (originalContentLeviNativeModule n c a).action (originalContentLeviGrading n c) =
      (a : ℂ) • LinearMap.id := by
  apply LinearMap.ext
  intro f
  change Module.Dual ℂ (originalContentLeviEigenModule n c ((a : ℂ) * Complex.I)).V at f
  apply LinearMap.ext
  intro v
  change -f ((originalContentLeviEigenModule n c ((a : ℂ) * Complex.I)).action
      (originalContentLeviGrading n c) v) = (a : ℂ) * f v
  rw [originalContentLeviEigenModule_grading]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, neg_mul, neg_neg]

/-- The common determinant power, on the full original Levi pair and
the actual native defining space at the chosen content. -/
def originalContentLeviDeterminantCharacter (a : ℝ) : PairCharacter (PLevi) :=
  pairDeterminantCharacter (originalContentLeviNativeModule n c a) (n + 1)

theorem originalContentLeviDeterminant_differential (a : ℝ) (Y : L) :
    (originalContentLeviDeterminantCharacter n c a).differential Y =
      ((n + 1 : ℕ) : ℂ) * LinearMap.trace ℂ
        (originalContentLeviNativeModule n c a).V
        ((originalContentLeviNativeModule n c a).action Y) := rfl

end ClassicalFPP.SectionFour
