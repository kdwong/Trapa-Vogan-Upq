import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.ParabolicDeterminantAdjoint
import ClassicalFPP.ParabolicRationalNormalization
import ClassicalFPP.ParabolicRhoTrace
import ClassicalFPP.PolynomialCharacterTwist

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups WithConv
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "κ" => realLieConjugation g₀
local notation "δ" => Q.compactLeviCoordinateConjugation hP
local notation "γ" => Q.leviPairConjugation hP

/-- The nilradical determinant is unitary for the algebraic conjugation on the
compact Levi, as an identity at every complex point paired with its conjugate. -/
theorem determinantCharacter_conjugate_mul (p : WithConv (B →ₐ[ℂ] ℂ)) :
    conj (((δ).point p).ofConv Q.determinantCharacter) * p.ofConv Q.determinantCharacter = 1 := by
  let p' := ((δ).point p).ofConv
  let T := atPoint p.ofConv Q.radicalCoaction
  let T' := atPoint p' Q.radicalCoaction
  let A := atPointLieEquiv p.ofConv Q.ambientPair.adjoint Q.ambient_preservesBracket
  have he (q : B →ₐ[ℂ] ℂ) (x : Q.u) :
      ((atPoint q Q.radicalCoaction x : Q.u) : 𝔤) =
        atPoint q Q.ambientPair.adjoint (x : 𝔤) :=
    (atPoint_natural q Q.u.incl.toLinearMap Q.radical_adjoint x).symm
  have hc (x : 𝔤) :
      κ (atPoint p' Q.ambientPair.adjoint x) = atPoint p.ofConv Q.ambientPair.adjoint (κ x) := by
    have h := (Q.ambientPairConjugation hP).adjoint ((δ).point p) x
    change κ (atPoint p' Q.ambientPair.adjoint x) =
      atPoint ((δ).point ((δ).point p)).ofConv Q.ambientPair.adjoint (κ x) at h
    rwa [(δ).point_involutive] at h
  have hi (x y : Q.u) : Q.radicalKillingPairing (T' x) (T y) = Q.radicalKillingPairing x y := by
    change killingForm ℂ 𝔤 (κ (T' x : 𝔤)) (T y : 𝔤) =
      killingForm ℂ 𝔤 (κ (x : 𝔤)) (y : 𝔤)
    rw [he p' x, he p.ofConv y, hc]
    simpa only [A, atPointLieEquiv_apply] using killingForm_of_equiv_apply A (κ (x : 𝔤)) (y : 𝔤)
  let := Q.radicalCoaction
  let E := LinearMap.equivOfIsUnitDet (f := T) (by
    rw [show T.det = p.ofConv Q.determinantCharacter from det_atPoint p.ofConv Q.radicalCoaction]
    exact (isUnit_det_coefficientMatrix (C := B) (Module.finBasis ℂ Q.u)).map p.ofConv)
  have hE (y : Q.u) : E y = T y := LinearMap.equivOfIsUnitDet_apply _ y
  have adjoint (x y : Q.u) : Q.radicalKillingPairing (T' x) y = Q.radicalKillingPairing x (E.symm y) := by
    have h := hi x (E.symm y)
    rw [← hE, E.apply_symm_apply] at h
    exact h
  have hdet := det_eq_conj_of_adjoint Q.radicalKillingPairing Q.radicalKillingPairing_separating
    T' E.symm.toLinearMap adjoint
  have hid : E.symm.toLinearMap.comp T = LinearMap.id := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ← hE]
    exact E.symm_apply_apply y
  change conj (p' Q.determinantCharacter) * p.ofConv Q.determinantCharacter = 1
  rw [← show T'.det = p' Q.determinantCharacter from det_atPoint p' Q.radicalCoaction,
    ← show T.det = p.ofConv Q.determinantCharacter from det_atPoint p.ofConv Q.radicalCoaction,
    ← hdet, ← LinearMap.det_comp, hid, LinearMap.det_id]

variable (Z : Representations.{v} Q.leviPair)

private theorem determinantPower_tangent (D : AlgebraicGroupLieAlgebra ℂ B) (n : ℕ) :
    tangentFunctional B D (Q.determinantCharacter ^ n) =
      (n : ℂ) * tangentFunctional B D Q.determinantCharacter := by
  have h := Q.determinantCharacter_groupLike.counit_eq_one
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    have hzero := tangentFunctional_mul (B := B) D 1 1
    have hc : Coalgebra.counit (R := ℂ) (1 : B) = 1 :=
      map_one (Bialgebra.counitAlgHom ℂ B)
    simp only [one_mul, hc, mul_one] at hzero
    have he := congrArg (fun z : ℂ ↦ z - tangentFunctional B D 1) hzero
    simpa only [sub_self, add_sub_cancel_left] using he.symm
  | succ n ih =>
    rw [pow_succ, tangentFunctional_mul, ih, h, ← Bialgebra.counitAlgHom_apply, map_pow]
    simp only [Bialgebra.counitAlgHom_apply, h, one_pow, mul_one, one_mul, Nat.cast_succ]
    rw [add_mul, one_mul]

private theorem determinantTrace_eq_halfTrace (n : ℕ) (x : Q.l) :
    (2 * (n : ℂ)) * Q.leviRhoUCharacter x = (n : ℂ) * Q.determinantTrace x := by
  change (2 * (n : ℂ)) * ((1 / 2 : ℂ) * Q.determinantTrace x) = _
  ring

/-- The real half-trace deformation at parameter twice a nonnegative integer
is a genuine algebraic joint module, obtained by the corresponding determinant power. -/
def determinantPowerLevi (n : ℕ) : Representations.{v} Q.leviPair :=
  Z.twistCharacter ⟨Q.determinantCharacter ^ n, Q.determinantCharacter_groupLike.pow⟩
    (characterTwistAt Z.V Z.action Q.leviRhoUCharacter (2 * (n : ℂ)))
    ((n : ℂ) • Q.determinantTrace)
    (by
      intro x v
      rw [characterTwistAt_apply, Q.determinantTrace_eq_halfTrace]
      rfl)
    (by
      intro x
      rw [LinearMap.rTensor_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        Q.determinantTrace_rational, TensorProduct.smul_tmul'])
    (by
      intro D
      rw [LinearMap.smul_apply, smul_eq_mul, Q.determinantTrace_tangent, Q.determinantPower_tangent])

theorem determinantPowerLevi_action (n : ℕ) :
    (Q.determinantPowerLevi Z n).action =
      characterTwistAt Z.V Z.action Q.leviRhoUCharacter (2 * (n : ℂ)) := rfl

theorem determinantPowerLevi_coaction (n : ℕ) :
    (Q.determinantPowerLevi Z n).coaction =
      (letI := Z.coaction
       twist (V := Z.V) ⟨Q.determinantCharacter ^ n, Q.determinantCharacter_groupLike.pow⟩) :=
  Q.leviPresentation.action_injective (Representations.action_coaction (Q.determinantPowerLevi Z n))

private theorem determinantPowerLevi_atPoint (n : ℕ) (p : B →ₐ[ℂ] ℂ) (x : Z.V) :
    atPoint p (Q.determinantPowerLevi Z n).coaction x =
      p (Q.determinantCharacter ^ n) • atPoint p Z.coaction x := by
  rw [Q.determinantPowerLevi_coaction]
  change LinearMap.tensorComponent p.toLinearMap (shift Z.V (Q.determinantCharacter ^ n) (Z.coact x)) =
    p (Q.determinantCharacter ^ n) • LinearMap.tensorComponent p.toLinearMap (Z.coact x)
  generalize Z.coact x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu, smul_add]
  | tmul v b => simp [shift, LinearMap.lTensor_tmul, smul_smul]

/-- The determinant-power twist preserves the invariant Hermitian form on the
unchanged inducing vector space. -/
def determinantPowerLeviInvariantHermitianForm (n : ℕ) (H : Z.InvariantHermitianForm γ) :
    (Q.determinantPowerLevi Z n).InvariantHermitianForm γ where
  toForm := H.toForm
  hermitian := H.hermitian
  lieInvariant := by
    intro x (v : Z.V) (w : Z.V)
    let τ := Q.determinantTrace
    have ht : τ (Q.leviConjugation x) = -conj (τ x) := Q.trace_radicalAction_levi_conjugation x
    let A := characterTwistAt Z.V Z.action Q.leviRhoUCharacter (2 * (n : ℂ))
    change H.toForm (A x v) w = H.toForm v (-A (Q.leviConjugation x) w)
    simp only [A, characterTwistAt_apply, Q.determinantTrace_eq_halfTrace]
    change H.toForm (Z.action x v + ((n : ℂ) * τ x) • v) w =
      H.toForm v (-(Z.action (Q.leviConjugation x) w + ((n : ℂ) * τ (Q.leviConjugation x)) • w))
    rw [ht]
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
      neg_add, map_neg, mul_neg, neg_smul, neg_neg, map_mul, map_natCast]
    have hb := H.lieInvariant x v w
    change H.toForm (Z.action x v) w = H.toForm v (-Z.action (Q.leviConjugation x) w) at hb
    exact congrArg (fun z : ℂ ↦ z + ((n : ℂ) * conj (τ x)) • H.toForm v w)
      (by simpa only [map_neg] using hb)
  compactInvariant := by
    intro p (v : Z.V) (w : Z.V)
    let p' := ((δ).point p).ofConv
    let d := Q.determinantCharacter
    have hp : conj (p' (d ^ n)) * p.ofConv (d ^ n) = 1 := by
      rw [map_pow, map_pow, map_pow, ← mul_pow, Q.determinantCharacter_conjugate_mul hP p, one_pow]
    change H.toForm (atPoint p' (Q.determinantPowerLevi Z n).coaction v)
      (atPoint p.ofConv (Q.determinantPowerLevi Z n).coaction w) = H.toForm v w
    rw [Q.determinantPowerLevi_atPoint, Q.determinantPowerLevi_atPoint, map_smulₛₗ H.toForm,
      LinearMap.smul_apply, map_smul, smul_smul, hp, one_smul]
    exact H.compactInvariant p v w

/-- Nonnegative integral powers of the nilradical determinant preserve
unitarizability of the inducing Levi module. -/
theorem determinantPowerLevi_isUnitarizable (hZ : Z.IsUnitarizable γ) (n : ℕ) :
    (Q.determinantPowerLevi Z n).IsUnitarizable γ := by
  obtain ⟨H, hH⟩ := hZ
  exact ⟨Q.determinantPowerLeviInvariantHermitianForm hP Z n H, hH⟩

end ClassicalFPP.ProperThetaStableParabolic
