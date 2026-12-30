import ClassicalFPP.SectionFourLemma47DiagonalDifferential
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourOriginalPhaseCoordinates

/-! Evaluation of an original compact diagonal weight on its torus. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups TauCeti.GeneralLinear
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "I" => Fin n
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => DiagonalLaurentCoordinate I
local notation "F" => originalNativeCompactLieEquiv n
local notation "E" => originalCompactTangentEquiv n
local notation "φ" => lemma47NativeDiagonalCoordinate n

/-- Evaluation of the native coordinates gives the matrix of the original
compact group point in the native phase. -/
theorem lemma47NativeCompactHopfEquiv_atPoint (p : WithConv (A →ₐ[ℂ] ℂ)) :
    ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map p.ofConv =
      ((originalNativeSymplecticMatrixCoordinates n).points p).val := by
  have h := congrArg (fun X : Matrix (I ⊕ I) (I ⊕ I) A ↦ X.toBlocks₂₂)
    (compactUniversalCayley_eq_blocks n)
  simp only [Matrix.toBlocks_fromBlocks₂₂] at h
  rw [lemma47NativeCompactHopfEquiv_matrix, ← h]
  change ((scalarSymplecticCayley (compactComplexDefiningMatrix n)).map p.ofConv).toBlocks₂₂ = _
  rw [scalarSymplecticCayley_map, ← compactSymplecticDefiningPoints_matrix]
  have hP : scalarSymplecticCayleyMatrix I ℂ = symplecticCayleyMatrix I := by
    ext i j
    simp [scalarSymplecticCayleyMatrix]
  have hR : scalarSymplecticCayleyInverse I ℂ = symplecticCayleyInverse I := by
    ext i j
    simp [scalarSymplecticCayleyInverse]
  rw [scalarSymplecticCayley_apply, hP, hR, symplecticComplexCompactEquiv_conjugation,
    originalNativeSymplecticMatrixCoordinates_points]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The actual native torus coaction on an original integral weight
vector has the corresponding Laurent monomial. -/
theorem lemma47OriginalDiagonalWeight_coact (c : RationalRepresentation A₀ V)
    (β : I → ℤ) (v : V) (h : ∀ i,
      originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v) :
    (corestrictRationalComodule (φ).toCoalgHom c).coact v =
      v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
  apply diagonalLaurent_coact_of_eigen
  intro i
  let D := coordinateTangentMap (φ) (diagonalLaurentTangent i)
  let X := (F) ((E).symm D)
  have hX : X = Matrix.single i i (1 : ℂ) :=
    lemma47NativeDiagonalCoordinate_tangent n i
  have he := h i
  rw [← hX] at he
  change LinearMap.tensorComponent
    (tangentFunctional A ((E) ((F).symm ((F) ((E).symm D))))) (c.coact v) = _ at he
  rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply] at he
  change LinearMap.tensorComponent (diagonalLaurentExponent i)
    (TensorProduct.map LinearMap.id (φ).toCoalgHom.toLinearMap (c.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← diagonalLaurentTangent_functional,
    ← coordinateTangentMap_functional]
  exact he

/-- Evaluation on the native torus acts on an original diagonal weight
vector by its Laurent character. -/
theorem lemma47OriginalDiagonalWeight_atPoint (c : RationalRepresentation A₀ V)
    (β : I → ℤ) (v : V) (h : ∀ i,
      originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (p : T →ₐ[ℂ] ℂ) :
    atPoint (p.comp (φ).toAlgHom) c v = p (diagonalLaurentMonomial β) • v := by
  rw [← pairCoordinate_corestrict_atPoint (φ) c p v]
  change LinearMap.tensorComponent p.toLinearMap
    ((corestrictRationalComodule (φ).toCoalgHom c).coact v) = _
  rw [lemma47OriginalDiagonalWeight_coact n c β v h, LinearMap.tensorComponent_tmul]
  rfl

/-- Every compact point with the given native diagonal matrix acts on
the corresponding weight line by the product of the prescribed powers. -/
theorem lemma47OriginalDiagonalWeight_atNativeDiagonalPoint (c : RationalRepresentation A₀ V)
    (β : I → ℤ) (v : V) (h : ∀ i,
      originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (p : A →ₐ[ℂ] ℂ) (z : I → ℂˣ)
    (hp : ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map p =
      Matrix.diagonal fun i ↦ (z i : ℂ)) :
    atPoint p c v = (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • v := by
  let f := (lemma47NativeCompactHopfEquiv n).toAlgEquiv.toAlgHom
  let q := lemma47NativeDiagonalPoint n z
  have hq : p.comp f = q.comp f := by
    apply coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    have he := hp.trans (lemma47NativeDiagonalPoint_matrix n z).symm
    have hh := congrArg (fun W : Matrix I I ℂ ↦ W i j) he
    change p (lemma47NativeCompactHopfEquiv n (genericMatrix ℂ n i j)) =
      q (lemma47NativeCompactHopfEquiv n (genericMatrix ℂ n i j))
    exact hh
  have he : p = q := by
    apply AlgHom.ext
    intro a
    obtain ⟨b, rfl⟩ := (lemma47NativeCompactHopfEquiv n).surjective a
    exact AlgHom.congr_fun hq b
  rw [he]
  have hd := lemma47OriginalDiagonalWeight_atPoint n c β v h (diagonalLaurentEvaluation n z)
  rw [diagonalLaurentEvaluation_monomial] at hd
  exact hd

/-- An eigenvector for all the actual diagonal points of the original
compact group has the corresponding integral differential weight. -/
theorem lemma47OriginalDiagonalWeight_of_atPoint (c : RationalRepresentation A₀ V)
    (β : I → ℤ) (v : V)
    (h : ∀ z : I → ℂˣ, atPoint (lemma47NativeDiagonalPoint n z) c v =
      (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • v) :
    ∀ i, originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v := by
  let d := corestrictRationalComodule (φ).toCoalgHom c
  have hd : d.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
    apply diagonalLaurent_coact_of_separating_eigenvalues d
      (fun z : I → ℂˣ ↦ (diagonalLaurentEvaluation n z).toLinearMap)
    · exact diagonalLaurentEvaluation_separates_monomials n
    · intro z
      change atPoint (diagonalLaurentEvaluation n z) d v =
        diagonalLaurentEvaluation n z (diagonalLaurentMonomial β) • v
      rw [pairCoordinate_corestrict_atPoint, diagonalLaurentEvaluation_monomial]
      exact h z
  intro i
  let D := coordinateTangentMap (φ) (diagonalLaurentTangent i)
  let X := (F) ((E).symm D)
  have hX : X = Matrix.single i i (1 : ℂ) := lemma47NativeDiagonalCoordinate_tangent n i
  rw [← hX]
  change LinearMap.tensorComponent
    (tangentFunctional A ((E) ((F).symm ((F) ((E).symm D))))) (c.coact v) = _
  rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply, coordinateTangentMap_functional,
    diagonalLaurentTangent_functional]
  change LinearMap.tensorComponent ((diagonalLaurentExponent i).comp (φ).toCoalgHom.toLinearMap)
    (c.coact v) = _
  have he : LinearMap.tensorComponent (diagonalLaurentExponent i) (d.coact v) =
      LinearMap.tensorComponent ((diagonalLaurentExponent i).comp (φ).toCoalgHom.toLinearMap) (c.coact v) := by
    change LinearMap.tensorComponent (diagonalLaurentExponent i)
      (TensorProduct.map LinearMap.id (φ).toCoalgHom.toLinearMap (c.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rw [← he, hd, LinearMap.tensorComponent_tmul, diagonalLaurentExponent_monomial]

end ClassicalFPP.SectionFour
