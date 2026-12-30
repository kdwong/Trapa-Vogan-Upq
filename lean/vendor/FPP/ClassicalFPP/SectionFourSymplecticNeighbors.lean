import ClassicalFPP.SectionFourSymplecticNoncompact
import ClassicalFPP.SectionFourPieriCompact
import ClassicalFPP.RationalComoduleProduct

/-! The symmetric summands and neighbour occurrences in the original
noncompact rational representation, under symplectic matrix coordinates. -/

noncomputable section
open LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {I : Type*} [Fintype I] [LinearOrder I]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- Matrix coordinates for the ambient Lie algebra, its noncompact
summand, and its original rational compact point action. -/
structure SymplecticCartanMatrixCoordinates (P : CartanPair A₀ g₀)
    (I : Type*) [Fintype I] [LinearOrder I] where
  lie : 𝔤 ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ
  noncompact_iff : ∀ X, X ∈ P.p ↔ lie X ∈ symplecticNoncompactSpace I
  points : WithConv (A →ₐ[ℂ] ℂ) →* Matrix.GeneralLinearGroup I ℂ
  adjoint : ∀ k X,
    (lie (atPoint k.ofConv P.adjoint X)).val =
      symplecticLeviGroupMatrix (points k) * (lie X).val *
        symplecticLeviGroupMatrix (points k)⁻¹

variable (C : SymplecticCartanMatrixCoordinates P I) (D : CompactWeightData P)

def symplecticNativeNoncompactCoordinates :
    D.noncompact ≃ₗ[ℂ] symplecticNoncompactSpace I where
  toFun X := ⟨C.lie X.val, (C.noncompact_iff X.val).mp (by
    rw [← D.noncompact_carrier]
    exact X.property)⟩
  invFun X := ⟨C.lie.symm X.val, by
    letI := P.adjoint
    change C.lie.symm X.val ∈ D.noncompact.toSubmodule
    rw [D.noncompact_carrier, C.noncompact_iff, C.lie.apply_symm_apply]
    exact X.property⟩
  left_inv X := Subtype.ext (C.lie.symm_apply_apply X.val)
  right_inv X := Subtype.ext (C.lie.apply_symm_apply X.val)
  map_add' X Y := Subtype.ext (map_add C.lie X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul C.lie c X.val)

def symplecticNativeNoncompactEquiv :
    (symmetricMatrices I × symmetricMatrices I) ≃ₗ[ℂ] D.noncompact :=
  symplecticNoncompactEquiv.trans (symplecticNativeNoncompactCoordinates C D).symm

def symplecticNativeUpper : symmetricMatrices I →ₗ[ℂ] D.noncompact := by
  letI := P.adjoint
  refine (C.lie.symm.toLinearMap.comp symplecticUpper).codRestrict D.noncompact.toSubmodule ?_
  intro B
  change C.lie.symm (symplecticUpper B) ∈ D.noncompact.toSubmodule
  rw [D.noncompact_carrier, C.noncompact_iff, C.lie.apply_symm_apply]
  exact ⟨rfl, rfl⟩

def symplecticNativeLower : symmetricMatrices I →ₗ[ℂ] D.noncompact := by
  letI := P.adjoint
  refine (C.lie.symm.toLinearMap.comp symplecticLower).codRestrict D.noncompact.toSubmodule ?_
  intro B
  change C.lie.symm (symplecticLower B) ∈ D.noncompact.toSubmodule
  rw [D.noncompact_carrier, C.noncompact_iff, C.lie.apply_symm_apply]
  exact ⟨rfl, rfl⟩

theorem symplecticNativeUpper_injective : Function.Injective (symplecticNativeUpper C D) := by
  intro B B' h
  apply symplecticUpper_injective
  apply C.lie.symm.injective
  exact congrArg Subtype.val h

theorem symplecticNativeLower_injective : Function.Injective (symplecticNativeLower C D) := by
  intro B B' h
  apply symplecticLower_injective
  apply C.lie.symm.injective
  exact congrArg Subtype.val h

theorem symplecticNativeNoncompactEquiv_apply (B C' : symmetricMatrices I) :
    symplecticNativeNoncompactEquiv C D (B, C') =
      symplecticNativeUpper C D B + symplecticNativeLower C D C' := by
  apply Subtype.ext
  exact map_add C.lie.symm (symplecticUpper B) (symplecticLower C')

theorem symplecticNative_noncompact_decomposition (X : D.noncompact) :
    ∃ B C', X = symplecticNativeUpper C D B + symplecticNativeLower C D C' := by
  obtain ⟨⟨B, C'⟩, h⟩ := (symplecticNativeNoncompactEquiv C D).surjective X
  exact ⟨B, C', h.symm.trans (symplecticNativeNoncompactEquiv_apply C D B C')⟩

theorem symplecticNativeUpper_atPoint (k : WithConv (A →ₐ[ℂ] ℂ))
    (B : symmetricMatrices I) :
    letI := P.adjoint
    atPoint k.ofConv D.noncompact.instComodule (symplecticNativeUpper C D B) =
      symplecticNativeUpper C D (symmetricCongruence (C.points k).val B) := by
  letI := P.adjoint
  apply Subtype.ext
  apply C.lie.injective
  apply Subtype.ext
  have hn := atPoint_natural k.ofConv D.noncompact.subtype.toLinearMap
    D.noncompact.subtype.map_coact (symplecticNativeUpper C D B)
  change atPoint k.ofConv P.adjoint (symplecticNativeUpper C D B).val =
    (atPoint k.ofConv D.noncompact.instComodule (symplecticNativeUpper C D B)).val at hn
  rw [← hn]
  change (C.lie (atPoint k.ofConv P.adjoint (C.lie.symm (symplecticUpper B)))).val =
    (C.lie (C.lie.symm (symplecticUpper (symmetricCongruence (C.points k).val B)))).val
  rw [C.adjoint k]
  change symplecticLeviGroupMatrix (C.points k) *
    (C.lie (C.lie.symm (symplecticUpper B))).val *
      symplecticLeviGroupMatrix (C.points k)⁻¹ =
    (C.lie (C.lie.symm (symplecticUpper (symmetricCongruence (C.points k).val B)))).val
  simp only [C.lie.apply_symm_apply]
  exact symplecticUpper_group_conjugation _ _

theorem symplecticNativeLower_atPoint (k : WithConv (A →ₐ[ℂ] ℂ))
    (B : symmetricMatrices I) :
    letI := P.adjoint
    atPoint k.ofConv D.noncompact.instComodule (symplecticNativeLower C D B) =
      symplecticNativeLower C D (dualSymmetricCongruence (C.points k) B) := by
  letI := P.adjoint
  apply Subtype.ext
  apply C.lie.injective
  apply Subtype.ext
  have hn := atPoint_natural k.ofConv D.noncompact.subtype.toLinearMap
    D.noncompact.subtype.map_coact (symplecticNativeLower C D B)
  change atPoint k.ofConv P.adjoint (symplecticNativeLower C D B).val =
    (atPoint k.ofConv D.noncompact.instComodule (symplecticNativeLower C D B)).val at hn
  rw [← hn]
  change (C.lie (atPoint k.ofConv P.adjoint (C.lie.symm (symplecticLower B)))).val =
    (C.lie (C.lie.symm (symplecticLower (dualSymmetricCongruence (C.points k) B)))).val
  rw [C.adjoint k]
  change symplecticLeviGroupMatrix (C.points k) *
    (C.lie (C.lie.symm (symplecticLower B))).val *
      symplecticLeviGroupMatrix (C.points k)⁻¹ =
    (C.lie (C.lie.symm (symplecticLower (dualSymmetricCongruence (C.points k) B)))).val
  simp only [C.lie.apply_symm_apply]
  exact symplecticLower_group_conjugation _ _

theorem coaction_and_inclusion_of_point_injection
    {B U V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (hB : AlgebraicPointsSeparate B) (c : TauCeti.Comodule ℂ B V)
    (f : U →ₗ[ℂ] V) (hf : Function.Injective f)
    (a : (B →ₐ[ℂ] ℂ) → U → U)
    (ha : ∀ p u, atPoint p c (f u) = f (a p u)) :
    ∃ d : TauCeti.Comodule ℂ B U,
      (∃ F : letI := d; letI := c; Hom ℂ B U V, F.toLinearMap = f) ∧
      ∀ p u, atPoint p d u = a p u := by
  let S := subcomoduleOfAlgebraicPoints hB c f.range (by
    rintro p _ ⟨u, rfl⟩
    exact ⟨a p u, (ha p u).symm⟩)
  let e : U ≃ₗ[ℂ] S := LinearEquiv.ofInjective f hf
  let d := transport S.instComodule e
  letI := c
  letI := S.instComodule
  letI := d
  let F : Hom ℂ B U V := S.subtype.comp (transportHom S.instComodule e)
  have hF : F.toLinearMap = f := rfl
  refine ⟨d, ⟨F, hF⟩, fun p u ↦ hf ?_⟩
  have hn := atPoint_natural p f (hF ▸ F.map_coact) u
  exact hn.symm.trans (ha p u)

/-- The symmetric-square action is the point action of an actual rational
subrepresentation of the original noncompact summand. -/
theorem exists_symplecticNativeUpperCoaction (hA : AlgebraicPointsSeparate A) :
    ∃ d : RationalRepresentation A₀ (symmetricMatrices I),
      (∃ F : letI := P.adjoint; letI := d; letI := D.noncompact.instComodule;
        Hom ℂ A (symmetricMatrices I) D.noncompact,
        F.toLinearMap = symplecticNativeUpper C D) ∧
      ∀ (k : WithConv (A →ₐ[ℂ] ℂ)) B,
        atPoint k.ofConv d B = symmetricCongruence (C.points k).val B := by
  letI := P.adjoint
  obtain ⟨d, hF, hd⟩ := coaction_and_inclusion_of_point_injection hA D.noncompact.instComodule
    (symplecticNativeUpper C D) (symplecticNativeUpper_injective C D)
    (fun p B ↦ symmetricCongruence (C.points (toConv p)).val B)
    (fun p B ↦ symplecticNativeUpper_atPoint C D (toConv p) B)
  exact ⟨d, hF, fun k B ↦ hd k.ofConv B⟩

/-- The contragredient symmetric-square action is the point action of an
actual rational subrepresentation of the original noncompact summand. -/
theorem exists_symplecticNativeLowerCoaction (hA : AlgebraicPointsSeparate A) :
    ∃ d : RationalRepresentation A₀ (symmetricMatrices I),
      (∃ F : letI := P.adjoint; letI := d; letI := D.noncompact.instComodule;
        Hom ℂ A (symmetricMatrices I) D.noncompact,
        F.toLinearMap = symplecticNativeLower C D) ∧
      ∀ (k : WithConv (A →ₐ[ℂ] ℂ)) B,
        atPoint k.ofConv d B = dualSymmetricCongruence (C.points k) B := by
  letI := P.adjoint
  obtain ⟨d, hF, hd⟩ := coaction_and_inclusion_of_point_injection hA D.noncompact.instComodule
    (symplecticNativeLower C D) (symplecticNativeLower_injective C D)
    (fun p B ↦ dualSymmetricCongruence (C.points (toConv p)) B)
    (fun p B ↦ symplecticNativeLower_atPoint C D (toConv p) B)
  exact ⟨d, hF, fun k B ↦ hd k.ofConv B⟩

/-- An occurrence in a rational noncompact subrepresentation is an
occurrence in the full tensor product defining a first-level neighbour. -/
theorem isNeighbor_of_noncompact_injection
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : RationalRepresentation A₀ W)
    (F : letI := P.adjoint; letI := d; letI := D.noncompact.instComodule;
      Hom ℂ A W D.noncompact)
    (hF : Function.Injective F.toLinearMap) (δ η : CompactType A₀)
    (hη : η.Occurs (compactPieriTensorCoaction δ d)) : D.IsNeighbor δ η := by
  letI := P.adjoint
  letI := d
  letI := D.noncompact.instComodule
  letI := δ.action
  letI := η.action
  letI := compactPieriTensorCoaction δ d
  letI := TauCeti.Comodule.tensor ℂ A (Fin δ.dim → ℂ) D.noncompact
  obtain ⟨f, hf⟩ := hη
  let G := (Hom.id ℂ A (Fin δ.dim → ℂ)).tensorMap F
  refine ⟨G.comp f, ?_⟩
  intro hzero
  apply hf
  apply LinearMap.ext
  intro v
  apply Module.Flat.lTensor_preserves_injective_linearMap F.toLinearMap hF
  have hv := LinearMap.congr_fun hzero v
  simpa [G, LinearMap.lTensor] using hv

end ClassicalFPP.SectionFour
