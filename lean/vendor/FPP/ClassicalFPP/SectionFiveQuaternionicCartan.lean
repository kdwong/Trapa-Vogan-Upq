import ClassicalFPP.SectionFiveQuaternionicComplexification
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedCartanInvolution

/-! The Cartan involution of the signature symplectic real Lie algebra. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "H[" ε "]" => doubledRealForm (Matrix.diagonal ε)
local notation "HC[" ε "]" => (H[ε]).map (algebraMap ℝ ℂ)

theorem quaternionicSymplecticReal_neg_star (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (X : quaternionicSymplecticRealLie ε) :
    -star X.val.val = HC[ε] * X.val.val * HC[ε] := by
  have h := (unitarySignatureConjugation_fixed_iff H[ε]
    (quaternionicSignatureForm_square ε hε) X.val.val).mpr X.property
  change -HC[ε] * star X.val.val * HC[ε] = X.val.val at h
  have he := congrArg Neg.neg (congrArg star h)
  simpa only [star_mul, star_neg, star_star,
    quaternionicSignatureForm_star, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc] using he.symm

private def quaternionicNegStar (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (X : quaternionicSymplecticRealLie ε) : quaternionicSymplecticRealLie ε :=
  ⟨⟨-star X.val.val, (LieAlgebra.Symplectic.sp I ℂ).neg_mem (symplectic_conjTranspose_mem X.val)⟩, by
    apply (unitarySignatureConjugation_fixed_iff H[ε] (quaternionicSignatureForm_square ε hε) _).mp
    change -HC[ε] * star (-star X.val.val) * HC[ε] = -star X.val.val
    simpa only [star_neg, star_star, Matrix.mul_neg, Matrix.neg_mul, neg_neg] using
      (quaternionicSymplecticReal_neg_star ε hε X).symm⟩

def quaternionicSymplecticCartan (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    quaternionicSymplecticRealLie ε ≃ₗ⁅ℝ⁆ quaternionicSymplecticRealLie ε where
  toFun := quaternionicNegStar ε hε
  invFun := quaternionicNegStar ε hε
  left_inv X := Subtype.ext (Subtype.ext (by change -star (-star X.val.val) = X.val.val; simp))
  right_inv X := Subtype.ext (Subtype.ext (by change -star (-star X.val.val) = X.val.val; simp))
  map_add' X Y := Subtype.ext (Subtype.ext (by
    change -star (X.val.val + Y.val.val) = -star X.val.val + -star Y.val.val
    rw [star_add, neg_add]))
  map_smul' c X := Subtype.ext (Subtype.ext (by
    change -star ((c : ℂ) • X.val.val) = (c : ℂ) • -star X.val.val
    simp [star_smul, smul_neg]))
  map_lie' {X Y} := Subtype.ext (Subtype.ext (by
    change -star (X.val.val * Y.val.val - Y.val.val * X.val.val) =
      (-star X.val.val) * (-star Y.val.val) - (-star Y.val.val) * (-star X.val.val)
    simp only [star_sub, star_mul, neg_mul_neg, neg_sub]))

theorem quaternionicSymplecticCartan_matrix (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (X : quaternionicSymplecticRealLie ε) :
    (quaternionicSymplecticCartan ε hε X).val.val = HC[ε] * X.val.val * HC[ε] :=
  quaternionicSymplecticReal_neg_star ε hε X

theorem quaternionicSymplecticCartan_involutive (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    Function.Involutive (quaternionicSymplecticCartan ε hε) :=
  (quaternionicSymplecticCartan ε hε).left_inv

instance quaternionicSymplecticRealLie_finite (ε : I → ℝ) :
    FiniteDimensional ℝ (quaternionicSymplecticRealLie ε) := by infer_instance

theorem quaternionicSymplecticRealLie_center (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    LieAlgebra.center ℝ (quaternionicSymplecticRealLie ε) = ⊥ := by
  apply bot_unique
  intro X hX
  have hc (Y : quaternionicSymplecticRealLie ε) : ⁅(Y : g), (X : g)⁆ = 0 :=
    congrArg (fun Z : quaternionicSymplecticRealLie ε ↦ Z.val)
      ((mem_maxTrivSubmodule ℝ _ _ X).mp hX Y)
  have hz : (X : g) ∈ LieAlgebra.center ℂ g := by
    apply (mem_maxTrivSubmodule ℂ g g (X : g)).mpr
    intro Y
    rw [← quaternionicSymplectic_parts ε hε Y, add_lie, smul_lie, hc, hc, smul_zero, add_zero]
  have he : (X : g) = 0 := by simpa only [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] using hz
  change X = 0
  exact Subtype.ext he

private theorem quaternionic_derived_cartan_positive (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    (cartanForm (derivedLieEquiv (quaternionicSymplecticCartan ε hε))).toQuadraticMap.PosDef := by
  let F := complexMatrixRealification.toLieHom.comp
    ((unitarySignatureLie H[ε]).incl.comp (quaternionicRealUnitaryIncl ε))
  apply posDef_derived_cartanForm_of_faithful_matrix (quaternionicSymplecticCartan ε hε) F
  · intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact complexMatrixRealification_injective h
  · intro X
    change complexMatrixRealification (-star X.val.val) = -(complexMatrixRealification X.val.val).transpose
    rw [map_neg, complexMatrixRealification_star]

theorem quaternionicSymplecticRealLie_isKilling (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    IsKilling ℝ (quaternionicSymplecticRealLie ε) := by
  have hr := hasCentralRadical_of_posDef_derived_cartanForm (quaternionicSymplecticCartan ε hε)
    (quaternionic_derived_cartan_positive ε hε)
  exact (hasTrivialRadical_iff_isKilling ℝ (quaternionicSymplecticRealLie ε)).mp
    ⟨hr.radical_eq_center.trans (quaternionicSymplecticRealLie_center ε hε)⟩

theorem quaternionicSymplecticCartan_isCartan (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    letI := quaternionicSymplecticRealLie_isKilling ε hε
    IsCartanInvolution (quaternionicSymplecticCartan ε hε) := by
  letI := quaternionicSymplecticRealLie_isKilling ε hε
  letI := hasCentralRadical_of_posDef_derived_cartanForm (quaternionicSymplecticCartan ε hε)
    (quaternionic_derived_cartan_positive ε hε)
  exact isCartanInvolution_of_posDef_derived _ (quaternionicSymplecticCartan_involutive ε hε)
    (quaternionic_derived_cartan_positive ε hε)

theorem quaternionicSymplecticComplexification_theta (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (z : ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :
    (quaternionicSymplecticComplexification ε hε
      (complexificationLieEquiv (quaternionicSymplecticCartan ε hε) z)).val =
      HC[ε] * (quaternionicSymplecticComplexification ε hε z).val * HC[ε] := by
  change (quaternionicSymplecticComplexificationMap ε
    (complexificationLieEquiv (quaternionicSymplecticCartan ε hε) z)).val =
      HC[ε] * (quaternionicSymplecticComplexificationMap ε z).val * HC[ε]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; change (0 : Matrix (I ⊕ I) (I ⊕ I) ℂ) = _; simp
  | add x y hx hy =>
    simp only [map_add]
    change _ + _ = HC[ε] *
      ((quaternionicSymplecticComplexificationMap ε x).val +
        (quaternionicSymplecticComplexificationMap ε y).val) * HC[ε]
    rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
  | tmul c X =>
    rw [complexificationLieEquiv_tmul, quaternionicSymplecticComplexificationMap_tmul,
      quaternionicSymplecticComplexificationMap_tmul]
    change c • (quaternionicSymplecticCartan ε hε X).val.val = HC[ε] * (c • X.val.val) * HC[ε]
    rw [quaternionicSymplecticCartan_matrix, Matrix.mul_smul, Matrix.smul_mul]

end ClassicalFPP.SectionFive
