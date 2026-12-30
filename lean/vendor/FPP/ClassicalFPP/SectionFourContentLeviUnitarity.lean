import Batteries.Tactic.OpenPrivate
import ClassicalFPP.SectionFourContentLeviFactorAction
import ClassicalFPP.SectionFourOriginalDeterminantUnitarity
import ClassicalFPP.SectionFourOriginalContentParabolic

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate ComplexOrder

set_option maxHeartbeats 500000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem rotation_centralizer_diagonal_zero {I : Type*} [Fintype I] [LinearOrder I]
    (d : I → ℂ) (X : LieAlgebra.Symplectic.sp I ℂ)
    (hX : Commute (Matrix.fromBlocks 0 (-Matrix.diagonal d) (Matrix.diagonal d) 0) X.val)
    (i : I) (hi : d i ≠ 0) : X.val (.inl i) (.inl i) = 0 := by
  have he := hX.eq
  rw [← Matrix.fromBlocks_toBlocks X.val] at he
  have hb := congrArg Matrix.toBlocks₁₂ he
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.toBlocks_fromBlocks₁₂] at hb
  have h := congrFun (congrFun hb i) i
  have hd : X.val.toBlocks₂₂ i i = -X.val.toBlocks₁₁ i i :=
    congrFun (congrFun (symplectic_diagonal_blocks X) i) i
  have he : -(d i * X.val.toBlocks₂₂ i i) = -(X.val.toBlocks₁₁ i i * d i) := by
    simpa only [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  rw [hd] at he
  change -(d i * -X.val (.inl i) (.inl i)) =
    -(X.val (.inl i) (.inl i) * d i) at he
  have hz : (2 : ℂ) * (d i * X.val (.inl i) (.inl i)) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).resolve_left hi

variable (n : ℕ) (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "J" => ContentLeviLevelAxes n c a
local notation "L" => originalRotationLeviLie n c
local notation "E" => originalContentLeviEigenModule n c ((a : ℂ) * Complex.I)
local notation "F" => originalContentLeviNativeModule n c a
local notation "χ" => originalContentLeviDeterminantCharacter n c a
local notation "γB" => CoordinateConjugation.complexification (compactLeviCoordinateAlgebra n c)
local notation "N" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ

local instance : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
local instance : Module.Flat ℂ B := Module.Flat.of_free

include ha in
private theorem content_rotation_diagonal_zero (Y : L) (i : J) :
    (symplecticComplexification Y.val).val (.inl i.val) (.inl i.val) = 0 := by
  have hc : (c i.val : ℂ) ≠ 0 := by
    have hi : c i.val ≠ 0 := by
      intro hz
      have hp := i.property
      rw [hz, abs_zero] at hp
      exact (ne_of_gt ha) hp.symm
    exact_mod_cast hi
  apply rotation_centralizer_diagonal_zero (fun k ↦ (c k : ℂ)) _ ?_ i.val hc
  have h := (mem_originalRotationLeviLie_matrix n c Y.val).mp Y.property
  convert h using 1 <;>
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [SectionSix.weightedRotation, Matrix.fromBlocks_map, Matrix.fromBlocks,
        Matrix.diagonal_apply, hij]

/-- The trace on each actual native positive-level defining space is
anti-invariant under the original real conjugation, on the full Levi. -/
theorem originalContentLeviFactor_trace_conjugation (Y : L) :
    (originalContentLeviFactorLie n c a ha (originalRotationLeviConjugation n c Y)).trace =
      -conj ((originalContentLeviFactorLie n c a ha Y).trace) := by
  change (∑ i : J, originalContentLeviFactorLie n c a ha
      (originalRotationLeviConjugation n c Y) i i) =
    -conj (∑ i : J, originalContentLeviFactorLie n c a ha Y i i)
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [originalContentLeviFactorLie_entry, originalContentLeviFactorLie_entry,
    content_rotation_diagonal_zero n c a ha Y i,
    content_rotation_diagonal_zero n c a ha (originalRotationLeviConjugation n c Y) i]
  have h := symplecticComplexification_conjugation n Y.val
  have he := congrArg (fun T : N ↦ T (.inl i.val) (.inr i.val)) h
  change (symplecticComplexification (originalRotationLeviConjugation n c Y).val).val
      (.inl i.val) (.inr i.val) =
    conj ((symplecticComplexification Y.val).val (.inl i.val) (.inr i.val)) at he
  rw [he]
  simp only [neg_zero, zero_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private def contentCompactForm : (E).V →ₗ⋆[ℂ] (E).V →ₗ[ℂ] ℂ := by
  letI := (originalContentLeviDefiningModule n c).coaction
  exact (matrixSesquilinear (1 : N)).domRestrict₁₂
    (originalContentLeviEigenspace n c ((a : ℂ) * Complex.I)).carrier.toSubmodule
    (originalContentLeviEigenspace n c ((a : ℂ) * Complex.I)).carrier.toSubmodule

private theorem contentCompactForm_separating : (contentCompactForm n c a).SeparatingLeft := by
  intro v hv
  apply Subtype.ext
  have hz := hv v
  change matrixSesquilinear (1 : N) v.val v.val = 0 at hz
  rw [matrixSesquilinear_apply, Matrix.one_mulVec] at hz
  exact dotProduct_star_self_eq_zero.mp hz

open private eigen_point_val from ClassicalFPP.SectionFourContentLeviFactorAction

private theorem content_matrix_invariant
    (k : WithConv (B →ₐ[ℂ] ℂ)) (v w : Fin n ⊕ Fin n → ℂ) :
    matrixSesquilinear (1 : N)
      ((compactLeviComplexDefiningMatrix n c).map ((γB).point k).ofConv *ᵥ v)
      ((compactLeviComplexDefiningMatrix n c).map k.ofConv *ᵥ w) =
    matrixSesquilinear (1 : N) v w := by
  have hm (f : B →ₐ[ℂ] ℂ) (u : Fin n ⊕ Fin n → ℂ) :
      atPoint f (originalCompactLeviDefiningGKModule n c).coaction u =
        (compactLeviComplexDefiningMatrix n c).map f *ᵥ u := by
    rw [originalCompactLeviPoint_defining_action, ← originalCompactLeviPoint_defining_matrix]
  have h := originalCompactLeviDefining_compact_form n c k v w
  rw [hm, hm] at h
  exact h

private theorem contentCompactForm_invariant
    (k : WithConv (B →ₐ[ℂ] ℂ)) (v w : (E).V) :
    contentCompactForm n c a (atPoint ((γB).point k).ofConv (E).coaction v)
      (atPoint k.ofConv (E).coaction w) = contentCompactForm n c a v w := by
  change matrixSesquilinear (1 : N)
    (atPoint ((γB).point k).ofConv (E).coaction v).val
    (atPoint k.ofConv (E).coaction w).val = matrixSesquilinear (1 : N) v.val w.val
  exact (congrArg₂ (matrixSesquilinear (1 : N) · ·)
    (eigen_point_val n c a ((γB).point k).ofConv v)
    (eigen_point_val n c a k.ofConv w)).trans
      (content_matrix_invariant n c k v.val w.val)

private theorem inverse_power_unitary {G : Type*} [Inv G] (d : ℕ)
    (x f : G → ℂ) (u v w : G) (hv : v⁻¹ = w)
    (hd : ∀ y, x y = f y⁻¹ ^ d) (h : conj (f w) * f u⁻¹ = 1) :
    conj (x v) * x u = 1 := by
  rw [hd, hd, hv, map_pow, ← mul_pow, h, one_pow]

include ha in
/-- The determinant character at a positive content is unitary on the
full original Levi, provided its real form is expressed by the original
Lie and coordinate conjugations. No other content level is excluded. -/
theorem originalContentLeviDeterminant_unitary
    (γ : PairConjugation (originalGradedLeviPair n c))
    (hlie : ∀ Y, γ.lie Y = originalRotationLeviConjugation n c Y)
    (hcoordinate : ∀ x, γ.coordinate.equiv x = (γB).equiv x) : (χ).IsUnitary γ := by
  constructor
  · intro Y
    rw [hlie, originalContentLeviDeterminant_factor_trace n c a ha,
      originalContentLeviDeterminant_factor_trace n c a ha,
      originalContentLeviFactor_trace_conjugation n c a ha, map_mul, map_natCast, mul_neg]
  · intro k
    have hdet (q : WithConv (B →ₐ[ℂ] ℂ)) :
        q.ofConv ((χ).value : B) = (atPoint (q⁻¹).ofConv (E).coaction).det ^ (n + 1) := by
      rw [originalContentLeviDeterminant_factor_point n c a ha,
        originalContentLeviFactorCompact_matrix, Matrix.det_transpose, LinearMap.det_toMatrix]
    have hp : γ.coordinate.point k = (γB).point k := by
      apply WithConv.ofConv_injective
      apply AlgHom.ext
      intro x
      exact congrArg (fun z : B ↦ conj (k.ofConv z)) (hcoordinate x)
    have h := det_atPoint_conjugate_mul (E).coaction (γB) (contentCompactForm n c a)
      (contentCompactForm_separating n c a) (contentCompactForm_invariant n c a) k⁻¹
    exact inverse_power_unitary (n + 1)
      (fun q : WithConv (B →ₐ[ℂ] ℂ) ↦ q.ofConv ((χ).value : B))
      (fun q ↦ (atPoint q.ofConv (E).coaction).det)
      k (γ.coordinate.point k) ((γB).point k⁻¹)
      ((congrArg Inv.inv hp).trans ((γB).point_inv k).symm) hdet h

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc
variable (hreal : (originalSymplecticCartanPair n).AdjointDefinedOverReal)

theorem originalContentParabolic_coordinate_conjugation
    (x : ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)) :
    ((Q).compactLeviCoordinateConjugation hreal).equiv x =
      (CoordinateConjugation.complexification
        (compactLeviCoordinateAlgebra n (signedContent μ))).equiv x := by
  obtain ⟨y, rfl⟩ := (Q).restriction_surjective x
  rw [(Q).compactLeviCoordinateConjugation_apply hreal]
  exact compactLeviComplexRestriction_conjugation n (signedContent μ) y

include ha in
/-- The determinant twist required in Lemma 4.2 is unitary for the
actual parabolic and the real conjugation occurring in the supplied 2.3. -/
theorem originalContentParabolicDeterminant_unitary :
    (originalContentLeviDeterminantCharacter n (signedContent μ) a).IsUnitary
      ((Q).leviPairConjugation hreal) := by
  apply originalContentLeviDeterminant_unitary n (signedContent μ) a ha
  · intro Y
    apply Subtype.ext
    rfl
  · exact originalContentParabolic_coordinate_conjugation n μ hμ hc hreal

end ClassicalFPP.SectionFour
