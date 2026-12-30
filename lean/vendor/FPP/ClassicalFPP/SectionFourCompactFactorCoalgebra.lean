import ClassicalFPP.SectionFourCompactFactorEvaluation
import TauCeti.Algebra.Bialgebra.TensorProduct

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem compactFactor_image_counit (n : ℕ) {S : Type*} [CommRing S] [Bialgebra ℂ S]
    (φ : coordinateHopfAlgebra ℂ n →ₐc[ℂ] S) :
    ((genericMatrix ℂ n).map φ.toAlgHom).map (Bialgebra.counitAlgHom ℂ S) = 1 := by
  ext i j
  change Coalgebra.counit (R := ℂ) (φ (genericMatrix ℂ n i j)) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
  rw [CoalgHomClass.counit_comp_apply]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) (map_counit_genericMatrix ℂ n)

private theorem compactFactor_image_comul (n : ℕ) {S : Type*} [CommRing S] [Bialgebra ℂ S]
    (φ : coordinateHopfAlgebra ℂ n →ₐc[ℂ] S) :
    ((genericMatrix ℂ n).map φ.toAlgHom).map (Bialgebra.comulAlgHom ℂ S) =
      ((genericMatrix ℂ n).map φ.toAlgHom).map
          (Algebra.TensorProduct.includeLeft : S →ₐ[ℂ] S ⊗[ℂ] S) *
        ((genericMatrix ℂ n).map φ.toAlgHom).map
          (Algebra.TensorProduct.includeRight : S →ₐ[ℂ] S ⊗[ℂ] S) := by
  ext i j
  have hc : Coalgebra.comul (R := ℂ) (φ (genericMatrix ℂ n i j)) =
      ∑ k, φ (genericMatrix ℂ n i k) ⊗ₜ[ℂ] φ (genericMatrix ℂ n k j) := by
    rw [← CoalgHomClass.map_comp_comul_apply φ]
    simp only [genericMatrix_apply, coordinateHopfAlgebra_comul_X,
      map_sum, TensorProduct.map_tmul]
    rfl
  change Coalgebra.comul (R := ℂ) (φ (genericMatrix ℂ n i j)) = _
  rw [hc, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.map_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

theorem compactFactor_coordinate_counit (n : ℕ) {S : Type*} [CommRing S] [Bialgebra ℂ S]
    (f : coordinateHopfAlgebra ℂ n →ₐ[ℂ] S) (V : Matrix (Fin n) (Fin n) S)
    (hf : (genericMatrix ℂ n).map f = V)
    (hV : V.map (Bialgebra.counitAlgHom ℂ S) = 1) :
    (Bialgebra.counitAlgHom ℂ S).comp f = Bialgebra.counitAlgHom ℂ (coordinateHopfAlgebra ℂ n) := by
  apply coordinateHopfAlgebra_algHom_ext ℂ n
  intro i j
  rw [← genericMatrix_apply]
  have hm : (genericMatrix ℂ n).map ((Bialgebra.counitAlgHom ℂ S).comp f) =
      (genericMatrix ℂ n).map (Bialgebra.counitAlgHom ℂ (coordinateHopfAlgebra ℂ n)) := by
    change ((genericMatrix ℂ n).map f).map (Bialgebra.counitAlgHom ℂ S) = _
    rw [hf, hV, map_counit_genericMatrix]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hm

theorem compactFactor_coordinate_comul (n : ℕ) {S : Type*} [CommRing S] [Bialgebra ℂ S]
    (f : coordinateHopfAlgebra ℂ n →ₐ[ℂ] S) (V : Matrix (Fin n) (Fin n) S)
    (hf : (genericMatrix ℂ n).map f = V)
    (hV : V.map (Bialgebra.comulAlgHom ℂ S) =
      V.map (Algebra.TensorProduct.includeLeft : S →ₐ[ℂ] S ⊗[ℂ] S) *
        V.map (Algebra.TensorProduct.includeRight : S →ₐ[ℂ] S ⊗[ℂ] S)) :
    (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom ℂ (coordinateHopfAlgebra ℂ n)) =
      (Bialgebra.comulAlgHom ℂ S).comp f := by
  let F := Algebra.TensorProduct.map f f
  have hL : ((genericMatrix ℂ n).map
      (Algebra.TensorProduct.includeLeft : coordinateHopfAlgebra ℂ n →ₐ[ℂ]
        coordinateHopfAlgebra ℂ n ⊗[ℂ] coordinateHopfAlgebra ℂ n)).map F =
        V.map (Algebra.TensorProduct.includeLeft : S →ₐ[ℂ] S ⊗[ℂ] S) := by
    ext i j
    change F (genericMatrix ℂ n i j ⊗ₜ[ℂ] (1 : coordinateHopfAlgebra ℂ n)) = V i j ⊗ₜ[ℂ] 1
    rw [Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg (fun x : S ↦ x ⊗ₜ[ℂ] (1 : S))
      (congrArg (fun M : Matrix (Fin n) (Fin n) S ↦ M i j) hf)
  have hR : ((genericMatrix ℂ n).map
      (Algebra.TensorProduct.includeRight : coordinateHopfAlgebra ℂ n →ₐ[ℂ]
        coordinateHopfAlgebra ℂ n ⊗[ℂ] coordinateHopfAlgebra ℂ n)).map F =
        V.map (Algebra.TensorProduct.includeRight : S →ₐ[ℂ] S ⊗[ℂ] S) := by
    ext i j
    change F ((1 : coordinateHopfAlgebra ℂ n) ⊗ₜ[ℂ] genericMatrix ℂ n i j) = (1 : S) ⊗ₜ[ℂ] V i j
    rw [Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg (fun x : S ↦ (1 : S) ⊗ₜ[ℂ] x)
      (congrArg (fun M : Matrix (Fin n) (Fin n) S ↦ M i j) hf)
  apply coordinateHopfAlgebra_algHom_ext ℂ n
  intro i j
  rw [← genericMatrix_apply]
  have hm : (genericMatrix ℂ n).map
      (F.comp (Bialgebra.comulAlgHom ℂ (coordinateHopfAlgebra ℂ n))) =
        (genericMatrix ℂ n).map ((Bialgebra.comulAlgHom ℂ S).comp f) := by
    change ((genericMatrix ℂ n).map (Bialgebra.comulAlgHom ℂ (coordinateHopfAlgebra ℂ n))).map F =
      ((genericMatrix ℂ n).map f).map (Bialgebra.comulAlgHom ℂ S)
    rw [map_comul_genericMatrix, Matrix.map_mul, hL, hR, hf, hV]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (S ⊗[ℂ] S) ↦ M i j) hm

variable (p q : ℕ) (a : ℝ)
local notation "Op" => coordinateHopfAlgebra ℂ p
local notation "Oq" => coordinateHopfAlgebra ℂ q
local notation "T" => Op ⊗[ℂ] Oq
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
local notation "O" => coordinateHopfAlgebra ℂ (p + q)

theorem compactFactorProductUnit_counit :
    (compactFactorProductUnit p q).val.map (Bialgebra.counitAlgHom ℂ T) = 1 := by
  apply (compactFactorMatrixBlocks p q ℂ).injective
  rw [← compactFactorMatrixBlocks_map p q (Bialgebra.counitAlgHom ℂ T),
    compactFactorProductUnit_blocks, Matrix.fromBlocks_map, map_one]
  have ht := compactFactor_image_counit p
    (TauCeti.Bialgebra.TensorProduct.includeLeft (H₁ := Op) (H₂ := Oq))
  have hb := compactFactor_image_counit q
    (TauCeti.Bialgebra.TensorProduct.includeRight (H₁ := Op) (H₂ := Oq))
  rw [TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom] at ht
  rw [TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom] at hb
  rw [ht, hb, Matrix.map_zero _ (map_zero (Bialgebra.counitAlgHom ℂ T))]
  exact Matrix.fromBlocks_one

theorem compactFactorProductUnit_comul :
    (compactFactorProductUnit p q).val.map (Bialgebra.comulAlgHom ℂ T) =
      (compactFactorProductUnit p q).val.map (Algebra.TensorProduct.includeLeft : T →ₐ[ℂ] T ⊗[ℂ] T) *
        (compactFactorProductUnit p q).val.map (Algebra.TensorProduct.includeRight : T →ₐ[ℂ] T ⊗[ℂ] T) := by
  let Δ := Bialgebra.comulAlgHom ℂ T
  let l : T →ₐ[ℂ] T ⊗[ℂ] T := Algebra.TensorProduct.includeLeft
  let r : T →ₐ[ℂ] T ⊗[ℂ] T := Algebra.TensorProduct.includeRight
  apply (compactFactorMatrixBlocks p q (T ⊗[ℂ] T)).injective
  rw [map_mul, ← compactFactorMatrixBlocks_map p q Δ,
    ← compactFactorMatrixBlocks_map p q l, ← compactFactorMatrixBlocks_map p q r,
    compactFactorProductUnit_blocks]
  simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero Δ),
    Matrix.map_zero _ (map_zero l), Matrix.map_zero _ (map_zero r),
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have ht := compactFactor_image_comul p
    (TauCeti.Bialgebra.TensorProduct.includeLeft (H₁ := Op) (H₂ := Oq))
  have hb := compactFactor_image_comul q
    (TauCeti.Bialgebra.TensorProduct.includeRight (H₁ := Op) (H₂ := Oq))
  rw [TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom] at ht
  rw [TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom] at hb
  rw [ht, hb]

theorem compactFactorReverseGeneralLinear_matrix :
    (genericMatrix ℂ (p + q)).map ((compactFactorReverseCoordinateHom p q a).comp
      (compactLeviGeneralLinearRestriction (p + q) (compactFactorSignedLevel p q a)).toAlgHom) =
        (compactFactorProductUnit p q).val := by
  change ((genericMatrix ℂ (p + q)).map
    (compactLeviGeneralLinearRestriction (p + q) (compactFactorSignedLevel p q a)).toAlgHom).map
      (compactFactorReverseCoordinateHom p q a) = _
  rw [compactLeviGeneralLinearRestriction_matrix, compactFactorReverseCoordinateHom_matrix]

theorem compactFactorReverseCoordinateHom_counit :
    (Bialgebra.counitAlgHom ℂ T).comp (compactFactorReverseCoordinateHom p q a) =
      Bialgebra.counitAlgHom ℂ B := by
  let ρ := compactLeviGeneralLinearRestriction (p + q) (compactFactorSignedLevel p q a)
  let σ := compactFactorReverseCoordinateHom p q a
  have h := compactFactor_coordinate_counit (p + q) (σ.comp ρ.toAlgHom)
    (compactFactorProductUnit p q).val (compactFactorReverseGeneralLinear_matrix p q a)
    (compactFactorProductUnit_counit p q)
  have hc : ((Bialgebra.counitAlgHom ℂ T).comp σ).comp ρ.toAlgHom =
      (Bialgebra.counitAlgHom ℂ B).comp ρ.toAlgHom := by
    rw [AlgHom.comp_assoc, h, BialgHom.counitAlgHom_comp]
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := compactLeviGeneralLinearRestriction_surjective (p + q) (compactFactorSignedLevel p q a) x
  exact AlgHom.congr_fun hc y

theorem compactFactorReverseCoordinateHom_comul :
    (Algebra.TensorProduct.map (compactFactorReverseCoordinateHom p q a)
      (compactFactorReverseCoordinateHom p q a)).comp (Bialgebra.comulAlgHom ℂ B) =
        (Bialgebra.comulAlgHom ℂ T).comp (compactFactorReverseCoordinateHom p q a) := by
  let ρ := compactLeviGeneralLinearRestriction (p + q) (compactFactorSignedLevel p q a)
  let σ := compactFactorReverseCoordinateHom p q a
  let ψ := σ.comp ρ.toAlgHom
  have h := compactFactor_coordinate_comul (p + q) ψ (compactFactorProductUnit p q).val
    (compactFactorReverseGeneralLinear_matrix p q a) (compactFactorProductUnit_comul p q)
  have hc : ((Algebra.TensorProduct.map σ σ).comp (Bialgebra.comulAlgHom ℂ B)).comp ρ.toAlgHom =
      ((Bialgebra.comulAlgHom ℂ T).comp σ).comp ρ.toAlgHom := by
    calc
      _ = (Algebra.TensorProduct.map σ σ).comp ((Bialgebra.comulAlgHom ℂ B).comp ρ.toAlgHom) :=
        AlgHom.comp_assoc _ _ _
      _ = (Algebra.TensorProduct.map σ σ).comp
          ((Algebra.TensorProduct.map ρ.toAlgHom ρ.toAlgHom).comp (Bialgebra.comulAlgHom ℂ O)) := by
        rw [BialgHom.map_comp_comulAlgHom]
      _ = (Algebra.TensorProduct.map ψ ψ).comp (Bialgebra.comulAlgHom ℂ O) := by
        rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp]
      _ = (Bialgebra.comulAlgHom ℂ T).comp ψ := h
      _ = _ := (AlgHom.comp_assoc _ _ _).symm
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := compactLeviGeneralLinearRestriction_surjective (p + q) (compactFactorSignedLevel p q a) x
  exact AlgHom.congr_fun hc y

end ClassicalFPP.SectionFour
