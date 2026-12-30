import ClassicalFPP.RationalPoints
import ClassicalFPP.PairTensor
import ClassicalFPP.ParabolicDeterminantAdjoint
import ClassicalFPP.ParabolicRationalNormalization
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.DeterminantUnitaryTwist

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing
universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "c₀" => complexificationConjugation g₀

/-- At every real point the adjoint action preserves the real Lie algebra. -/
def CartanPair.AdjointReal (P : CartanPair A₀ g₀) : Prop :=
  ∀ (k : A₀ →ₐ[ℝ] ℝ) (x : 𝔤),
    c₀ (atPoint (complexPoint A₀ k) P.adjoint x) =
      atPoint (complexPoint A₀ k) P.adjoint (c₀ x)

namespace ProperThetaStableParabolic

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- A point of the compact Levi is real if its image in the compact group is real. -/
def IsRealLeviPoint (p : B →ₐ[ℂ] ℂ) : Prop :=
  ∃ k : A₀ →ₐ[ℝ] ℝ, p.comp Q.restriction.toAlgHom = complexPoint A₀ k

private theorem ambient_atPoint (p : B →ₐ[ℂ] ℂ) (x : 𝔤) :
    atPoint p Q.ambientPair.adjoint x = atPoint (p.comp Q.restriction.toAlgHom) P.adjoint x := by
  let _ := P.adjoint
  change LinearMap.tensorComponent p.toLinearMap (Q.ambientPair.adjoint.coact x) = _
  rw [Q.ambient_adjoint, corestrict_coact_apply, LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

private theorem ambient_atPoint_commutes (hP : P.AdjointReal) {p : B →ₐ[ℂ] ℂ}
    (hp : Q.IsRealLeviPoint p) (x : 𝔤) :
    c₀ (atPoint p Q.ambientPair.adjoint x) = atPoint p Q.ambientPair.adjoint (c₀ x) := by
  obtain ⟨k, hk⟩ := hp
  simpa only [Q.ambient_atPoint, hk] using hP k x

/-- The determinant character of the nilradical has modulus one at real compact Levi points. -/
theorem determinantCharacter_unitary (hP : P.AdjointReal) {p : B →ₐ[ℂ] ℂ}
    (hp : Q.IsRealLeviPoint p) : conj (p Q.determinantCharacter) * p Q.determinantCharacter = 1 := by
  let T := atPoint p Q.radicalCoaction
  let A := atPointLieEquiv p Q.ambientPair.adjoint Q.ambient_preservesBracket
  have e (x : Q.u) : A (x : 𝔤) = (T x : 𝔤) := by
    rw [atPointLieEquiv_apply]
    exact atPoint_natural p Q.u.incl.toLinearMap Q.radical_adjoint x
  have he (x : 𝔤) : c₀ (A x) = A (c₀ x) := by
    simpa only [A, atPointLieEquiv_apply] using Q.ambient_atPoint_commutes hP hp x
  have hi (x y : Q.u) :
      Q.radicalKillingPairing (T x) (T y) = Q.radicalKillingPairing x y := by
    change killingForm ℂ 𝔤 (c₀ (T x : 𝔤)) (T y : 𝔤) =
      killingForm ℂ 𝔤 (c₀ (x : 𝔤)) (y : 𝔤)
    rw [← e, ← e, he, killingForm_of_equiv_apply]
  have h := conj_det_mul_det_eq_one Q.radicalKillingPairing Q.radicalKillingPairing_separating T hi
  rwa [show T.det = p Q.determinantCharacter from det_atPoint p Q.radicalCoaction] at h

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] (Z : Representations.{v} Q.leviPair)

local notation "Znorm" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair Znorm
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "adj" => complexEnvelopingAdjoint g₀
/-- The determinant-twisted action on the inducing space for the opposite parabolic. -/
abbrev normalizedOppositeAction := (Znorm).action.comp Q.oppositeLeviProjection

section Opposite
local notation "I₀" => Q.oppositeInducedPair Z
local notation "W" => compactLieInducedModule Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection)

/-- The action of a compact Levi point on opposite-parabolic induction. -/
def oppositeAtPoint (p : B →ₐ[ℂ] ℂ) : W →ₗ[ℂ] W :=
  atPoint p (I₀).coaction

private theorem oppositeGenerator_atPoint (p : B →ₐ[ℂ] ℂ) (x : Z.V) :
    Q.oppositeAtPoint Z p (j x) = j (atPoint p Z.coaction x) := by
  unfold oppositeAtPoint
  rw [Q.oppositeInducedPair_coaction]
  exact atPoint_natural p _ (Q.oppositeGenerator_rational Z) x

private theorem oppositeInduced_atPoint_covariant (p : B →ₐ[ℂ] ℂ) (Y : 𝔤) (x : W) :
    Q.oppositeAtPoint Z p (ι Y • x) =
      ι (atPoint p Q.ambientPair.adjoint Y) • Q.oppositeAtPoint Z p x := by
  exact Representations.atPoint_action (I₀) p Y x

private theorem invariant_conjugatedForm {M : Type*} [AddCommGroup M]
    [Module ℂ M] [Module U M] [IsScalarTower ℂ U M]
    (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ)
    (hH : ∀ (u : U) x y, H (u • x) y = H x (adj u • y))
    (A A' : 𝔤 →ₗ[ℂ] 𝔤) (hA : ∀ Y, c₀ (A' Y) = A (c₀ Y))
    (E E' : M →ₗ[ℂ] M)
    (hE : ∀ Y x, E (ι Y • x) = ι (A Y) • E x)
    (hE' : ∀ Y x, E' (ι Y • x) = ι (A' Y) • E' x) :
    let K := (H.comp E').compl₂ E
    ∀ (u : U) (x y : M), K (u • x) y = K x (adj u • y) := by
  intro K u x y
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x y with
  | «ι» Y =>
    change H (E' (ι Y • x)) (E y) = H (E' x) (E (adj (ι Y) • y))
    have hc (D : 𝔤) : adj (ι D) = ι (-c₀ D) := by
      rw [complexEnvelopingAdjoint_ι, map_neg]
    rw [hE', hH, hc (A' Y), hc Y, hA, hE, map_neg A]
  | algebraMap z =>
    rw [complexEnvelopingAdjoint_algebraMap, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, map_smulₛₗ, LinearMap.smul_apply, map_smul]
  | add u w hu hw =>
    simp only [add_smul, complexEnvelopingAdjoint_add, map_add, LinearMap.add_apply, hu, hw]
  | mul u w hu hw => simp only [mul_smul, complexEnvelopingAdjoint_mul, hu, hw]

private theorem oppositeInvariant_of_generators (p p' : B →ₐ[ℂ] ℂ)
    (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hH : ∀ (u : U) x y, H (u • x) y = H x (adj u • y))
    (hAdj : ∀ Y : 𝔤, c₀ (atPoint p' Q.ambientPair.adjoint Y) =
      atPoint p Q.ambientPair.adjoint (c₀ Y))
    (hgen : ∀ x y, H (Q.oppositeAtPoint Z p' (j x))
      (Q.oppositeAtPoint Z p (j y)) = H (j x) (j y)) (x y : W) :
    H (Q.oppositeAtPoint Z p' x) (Q.oppositeAtPoint Z p y) = H x y := by
  let E := Q.oppositeAtPoint Z p
  let E' := Q.oppositeAtPoint Z p'
  let K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := (H.comp E').compl₂ E
  have hK : ∀ (u : U) (x y : W), K (u • x) y = K x (adj u • y) :=
    invariant_conjugatedForm H hH (atPoint p Q.ambientPair.adjoint)
      (atPoint p' Q.ambientPair.adjoint) hAdj E E'
      (Q.oppositeInduced_atPoint_covariant Z p)
      (Q.oppositeInduced_atPoint_covariant Z p')
  have he : K = H := Q.oppositeEnvelopingPairing_ext Z.action hK hH hgen
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

set_option maxHeartbeats 500000 in
private theorem oppositeForm_counit (hP : P.AdjointDefinedOverReal)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) :
    ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, H.IsSymm ∧
      (∀ (v : Z.V) (x : W), H (j v) x = b.toForm v (Q.comparisonCounit Z x)) ∧
      ∀ (u : U) (x y : W), H (u • x) y = H x (adj u • y) := by
  obtain ⟨H, hsymm, hcoeff, hH⟩ :=
    Q.exists_oppositeEnvelopingHermitian Z.action b.toForm b.hermitian b.lieInvariant
  let N := compactLieInductionRelations Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection)
  let q : (U ⊗[ℂ] Z.V) →ₗ[ℂ] W := (N.mkQ).restrictScalars ℂ
  have hq (a : U) (w : Z.V) : q (a ⊗ₜ[ℂ] w) = a • j w := by
    have e := (N.mkQ).map_smul a ((1 : U) ⊗ₜ[ℂ] w)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at e
    exact e
  have hfull (v : Z.V) (x : W) : H (j v) x = b.toForm v (Q.comparisonCounit Z x) := by
    have e : (H (j v)).comp q = ((b.toForm v).comp (Q.comparisonCounit Z)).comp q := by
      apply TensorProduct.ext'
      intro a w
      change H (j v) (q (a ⊗ₜ[ℂ] w)) =
        b.toForm v (Q.comparisonCounit Z (q (a ⊗ₜ[ℂ] w)))
      have hc : Q.comparisonCounit Z (q (a ⊗ₜ[ℂ] w)) =
          (UniversalEnvelopingAlgebra.lift ℂ Z.action) (Q.envelopingProjection a) w :=
        (Q.comparisonCounit_mk Z (a ⊗ₜ[ℂ] w)).trans
          (Q.envelopingCoefficient_tmul Z a w)
      rw [hc, hq, hcoeff]
    obtain ⟨z, rfl⟩ := N.mkQ_surjective x
    exact LinearMap.congr_fun e z
  exact ⟨H, hsymm, hfull, hH⟩

set_option maxHeartbeats 750000 in
/-- Pairing an inducing vector with an arbitrary vector is computed by
the parabolic comparison counit and the original Levi form. -/
private theorem oppositeAlgebraicHermitian_counit (hP : P.AdjointDefinedOverReal)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) :
    ∃ H : (I₀).InvariantHermitianForm (Q.ambientPairConjugation hP),
      (∀ (v : Z.V) (x : W), H.toForm (j v) x = b.toForm v (Q.comparisonCounit Z x)) ∧
      ∀ (u : U) (x y : W), H.toForm (u • x) y = H.toForm x (adj u • y) := by
  obtain ⟨H, hsymm, hfull, hH⟩ := Q.oppositeForm_counit Z hP b
  have hbase (v w : Z.V) : H (j v) (j w) = b.toForm v w :=
    (hfull v (j w)).trans (congrArg (b.toForm v) (Q.comparisonCounit_generator Z w))
  refine ⟨⟨H, hsymm, ?_, ?_⟩, hfull, hH⟩
  · intro x u v
    let u' : W := u
    let v' : W := v
    change H (ι x • u') v' = H u' (-(ι (c₀ x) • v'))
    simpa only [complexEnvelopingAdjoint_ι, neg_smul] using hH (ι x) u' v'
  · intro p u v
    let γ := Q.ambientPairConjugation hP
    let p' := (γ.coordinate.point p).ofConv
    have hAdj (Y : 𝔤) : c₀ (atPoint p' Q.ambientPair.adjoint Y) =
        atPoint p.ofConv Q.ambientPair.adjoint (c₀ Y) := by
      have e := γ.adjoint (γ.coordinate.point p) Y
      rw [γ.coordinate.point_involutive p] at e
      exact e
    apply Q.oppositeInvariant_of_generators Z p.ofConv p' H hH hAdj
    intro x y
    rw [Q.oppositeGenerator_atPoint Z p' x, Q.oppositeGenerator_atPoint Z p.ofConv y]
    exact (hbase (atPoint p' Z.coaction x) (atPoint p.ofConv Z.coaction y)).trans
      ((b.compactInvariant p x y).trans (hbase x y).symm)

end Opposite

local notation "W" => compactLieInducedModule Q.oppositeParabolic (normalizedOppositeAction Q Z)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (normalizedOppositeAction Q Z)

/-- The compact action on normalized opposite-parabolic induction. -/
abbrev normalizedOppositeAtPoint (p : B →ₐ[ℂ] ℂ) : W →ₗ[ℂ] W :=
  Q.oppositeAtPoint (Znorm) p

set_option maxHeartbeats 1000000 in
/-- The normalized opposite induced form is invariant under the real points of the compact Levi. -/
theorem exists_normalizedOppositeInvariantHermitian (hP : P.AdjointReal)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ) (hs : b.IsSymm)
    (hb : ∀ (Y : Q.l) x y, b (Z.action Y x) y = b x (-Z.action (Q.leviConjugation Y) y))
    (hk : ∀ p, Q.IsRealLeviPoint p → ∀ x y, b (atPoint p Z.coaction x) (atPoint p Z.coaction y) = b x y) :
    ∃ H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, H.IsSymm ∧
      (∀ x y, H (j x) (j y) = b x y) ∧
      (∀ (u : U) x y, H (u • x) y = H x (adj u • y)) ∧
      ∀ p, Q.IsRealLeviPoint p → ∀ x y, H (Q.normalizedOppositeAtPoint Z p x) (Q.normalizedOppositeAtPoint Z p y) = H x y := by
  obtain ⟨H, hsymm, hcoeff, hH⟩ := Q.exists_oppositeEnvelopingHermitian (Znorm).action b hs
      (Q.leviDeterminantTwist_adjoint Z.action b hb)
  have hbase x y : H (j x) (j y) = b x y := by
    have h := hcoeff x y 1
    simp only [one_smul, envelopingProjection, ParabolicPBW.projection_one, map_one] at h
    exact h
  refine ⟨H, hsymm, hbase, hH, fun p hp ↦ ?_⟩
  apply Q.oppositeInvariant_of_generators (Znorm) p p H hH
    (Q.ambient_atPoint_commutes hP hp)
  intro x y
  erw [Q.oppositeGenerator_atPoint (Znorm) p x, Q.oppositeGenerator_atPoint (Znorm) p y,
    Q.normalizedLevi_atPoint_action Z p x, Q.normalizedLevi_atPoint_action Z p y, hbase, hbase]
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  erw [hk p hp x y]
  change p Q.determinantCharacter * conj (p Q.determinantCharacter) * b x y = b x y
  rw [mul_comm (p Q.determinantCharacter) (conj (p Q.determinantCharacter)),
    Q.determinantCharacter_unitary hP hp, one_mul]

/-- The nilradical determinant preserves the inducing Hermitian form for the
chosen conjugation of the algebraic Levi pair. -/
def normalizedLeviInvariantHermitianForm (hP : P.AdjointDefinedOverReal)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) :
    (Znorm).InvariantHermitianForm (Q.leviPairConjugation hP) where
  toForm := b.toForm
  hermitian := b.hermitian
  lieInvariant := Q.leviDeterminantTwist_adjoint Z.action b.toForm b.lieInvariant
  compactInvariant := by
    intro p x y
    let p' := ((Q.compactLeviCoordinateConjugation hP).point p).ofConv
    change b.toForm (atPoint p' (Znorm).coaction x)
      (atPoint p.ofConv (Znorm).coaction y) = b.toForm x y
    rw [Q.normalizedLevi_atPoint_action Z p' x, Q.normalizedLevi_atPoint_action Z p.ofConv y]
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_smul, RingHom.id_apply]
    have hdet : conj (p' Q.determinantCharacter) * p.ofConv Q.determinantCharacter = 1 :=
      Q.determinantCharacter_conjugate_mul hP p
    rw [mul_comm (p.ofConv Q.determinantCharacter), hdet, one_smul]
    exact b.compactInvariant p x y

/-- Pairing an inducing vector with an arbitrary vector is computed by
the parabolic comparison counit and the original Levi form. -/
theorem exists_normalizedOppositeAlgebraicHermitian_with_counit (hP : P.AdjointDefinedOverReal)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) :
    ∃ H : (I).InvariantHermitianForm (Q.ambientPairConjugation hP),
      (∀ (v : Z.V) (x : W), H.toForm (j v) x = b.toForm v (Q.comparisonCounit (Znorm) x)) ∧
      ∀ (u : U) (x y : W), H.toForm (u • x) y = H.toForm x (adj u • y) :=
  Q.oppositeAlgebraicHermitian_counit (Znorm) hP (Q.normalizedLeviInvariantHermitianForm Z hP b)

/-- The invariant normalized form restricts to the original Levi form. -/
theorem exists_normalizedOppositeAlgebraicHermitian (hP : P.AdjointDefinedOverReal)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) :
    ∃ H : (I).InvariantHermitianForm (Q.ambientPairConjugation hP),
      (∀ x y, H.toForm (j x) (j y) = b.toForm x y) ∧
      ∀ (u : U) (x y : W), H.toForm (u • x) y = H.toForm x (adj u • y) := by
  obtain ⟨H, he, hu⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hP b
  exact ⟨H, fun v w ↦ (he v (j w)).trans
    (congrArg (b.toForm v) (Q.comparisonCounit_generator (Znorm) w)), hu⟩

end ProperThetaStableParabolic
end ClassicalFPP
