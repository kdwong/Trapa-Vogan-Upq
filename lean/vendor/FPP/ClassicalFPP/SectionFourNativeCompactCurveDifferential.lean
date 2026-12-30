import ClassicalFPP.SectionFourGeneralLinearDifferential
import ClassicalFPP.SectionFourLemma47DiagonalConjugation

/-! Differentiation of original compact representations in native matrix coordinates. -/

noncomputable section

open ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open LieAlgebra Matrix TauCeti.GeneralLinear WithConv
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

local notation "I" => Fin n
local notation "M" => Matrix I I ℂ
local notation "G" => Matrix.GeneralLinearGroup I ℂ
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "J" => 𝓘(ℝ, M)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp I ℝ) := isKilling_sp

/-- The original defining phase and the native phase of a complex compact
point are related by inverse transpose. -/
theorem originalCompactGeneralLinearPoint_eq_native (s : G) :
    originalCompactGeneralLinearPoint n s =
      lemma47NativePointOfMatrix n (symplecticPhaseGeneralLinear s) := by
  let p := originalCompactGeneralLinearPoint n s
  let u := compactUniversalGeneralLinear n
  let φ : Matrix.GeneralLinearGroup I A →* G := Matrix.GeneralLinearGroup.map p.ofConv.toRingHom
  have hv : φ u = s := by
    apply Units.ext
    change u.val.map p.ofConv = s.val
    rw [← compactGeneralLinearHopfEquiv_matrix]
    ext i j
    change p.ofConv (compactGeneralLinearHopfEquiv n (genericMatrix ℂ n i j)) = s.val i j
    rw [originalCompactGeneralLinearPoint_apply, BialgEquiv.symm_apply_apply,
      generalLinearComplexPoint_matrix]
  have hi : (u⁻¹).val.map p.ofConv = (s⁻¹).val :=
    congrArg Units.val ((map_inv φ u).trans (congrArg Inv.inv hv))
  apply lemma47NativePoint_injective n
  rw [lemma47NativePointOfMatrix_apply]
  apply Units.ext
  rw [← lemma47NativeCompactHopfEquiv_atPoint, lemma47NativeCompactHopfEquiv_matrix,
    Matrix.transpose_map, hi, symplecticPhaseGeneralLinear_apply]

private theorem contMDiff_symplecticPhaseGeneralLinear :
    ContMDiff J J ∞ (symplecticPhaseGeneralLinear («I» := I)) := by
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv I I ℝ ℂ).toLinearMap.toContinuousLinearMap
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff J J ∞ (T ∘ Units.val ∘ Inv.inv)
  exact T.contMDiff.comp (Units.contMDiff_val.comp (contMDiff_inv J ∞))


/-- Regular functions on the rational compact group are smooth when
evaluated on its native complex matrix coordinates. -/
theorem nativeCompactPoint_contMDiff (a : A) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun g : G ↦ (lemma47NativePointOfMatrix n g).ofConv a) := by
  apply ((originalCompactGeneralLinearPoint_contMDiff n a).comp
    (contMDiff_symplecticPhaseGeneralLinear n)).congr
  intro g
  have h := originalCompactGeneralLinearPoint_eq_native n (symplecticPhaseGeneralLinear g)
  rw [symplecticPhaseGeneralLinear_involutive] at h
  exact congrArg (fun p : WithConv (A →ₐ[ℂ] ℂ) ↦ p.ofConv a) h.symm

/-- On a smooth curve through the identity of the native complex matrix
group, the velocity of a rational compact orbit is the native matrix Lie
action of the defining matrix velocity. -/
theorem nativeCompactCurve_orbit_hasDerivAt
    (γ : ℝ → G) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (h₀ : γ 0 = 1)
    (Z : M) (hZ : HasDerivAt (fun t ↦ (γ t).val) Z 0)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] (c : RationalRepresentation A₀ V) (v : V) :
    HasDerivAt (fun t ↦ atPoint (lemma47NativePointOfMatrix n (γ t)).ofConv c v)
      (originalCompactMatrixAction n c Z v) 0 := by
  let η : ℝ → G := symplecticPhaseGeneralLinear ∘ γ
  have hη : ContMDiff 𝓘(ℝ, ℝ) J ∞ η := (contMDiff_symplecticPhaseGeneralLinear n).comp hγ
  have hη₀ : η 0 = 1 := by rw [show η 0 = symplecticPhaseGeneralLinear (γ 0) from rfl, h₀, map_one]
  let D := originalCompactCurveTangent n η hη hη₀
  have hp (t : ℝ) : originalCompactGeneralLinearPoint n (η t) =
      lemma47NativePointOfMatrix n (γ t) := by
    rw [originalCompactGeneralLinearPoint_eq_native]
    exact congrArg (lemma47NativePointOfMatrix n) (symplecticPhaseGeneralLinear_involutive (γ t))
  have hDZ : originalNativeCompactLieEquiv n ((originalCompactTangentEquiv n).symm D) = Z := by
    rw [← lemma47NativeCompactTangent_matrix]
    ext i j
    let a := lemma47NativeCompactHopfEquiv n (genericMatrix ℂ n i j)
    have he (t : ℝ) : (originalCompactGeneralLinearPoint n (η t)).ofConv a = (γ t).val i j := by
      rw [hp]
      have hh := (lemma47NativeCompactHopfEquiv_atPoint n (lemma47NativePointOfMatrix n (γ t))).trans
        (congrArg Units.val (lemma47NativePointOfMatrix_apply n (γ t)))
      exact congrArg (fun T : M ↦ T i j) hh
    have h := originalCompactCurveTangent_hasDerivAt n η hη hη₀ a
    simp only [he] at h
    let L : M →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    exact h.unique (L.hasFDerivAt.comp_hasDerivAt 0 hZ)
  have hv := originalCompactCurve_tensor_hasDerivAt n η hη hη₀ (c.coact v)
  change HasDerivAt (fun t ↦ atPoint (originalCompactGeneralLinearPoint n (η t)).ofConv c v)
    (LinearMap.tensorComponent (tangentFunctional A D) (c.coact v)) 0 at hv
  have ha : originalCompactMatrixAction n c Z v =
      LinearMap.tensorComponent (tangentFunctional A D) (c.coact v) := by
    rw [← hDZ]
    change LinearMap.tensorComponent (tangentFunctional A ((originalCompactTangentEquiv n)
      ((originalNativeCompactLieEquiv n).symm
        ((originalNativeCompactLieEquiv n) ((originalCompactTangentEquiv n).symm D))))) (c.coact v) = _
    rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
  simpa only [hp, ha] using hv

/-- An orbit comparison along a smooth native matrix curve identifies the
imaginary differential of the original finite compact representation
with the matrix Lie action multiplied by the imaginary unit. -/
theorem imaginaryFiniteDifferential_eq_nativeCompactCurve
    {E H K U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IK : ModelWithCorners ℝ E H} [Group K]
    [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (hU : Module.Finite ℂ U) (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation («I» := IK) hU τ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) IK ∞ r) (hr₀ : r 0 = 1)
    (γ : ℝ → G) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, M) ∞ γ) (hγ₀ : γ 0 = 1)
    (Z : M) (hZ : HasDerivAt (fun t ↦ (γ t).val) Z 0)
    (c : RationalRepresentation A₀ V) (F : U →ₗ[ℂ] V)
    (hF : ∀ t u, F (τ (r t) u) = atPoint (lemma47NativePointOfMatrix n (γ t)).ofConv c (F u))
    (u : U) :
    F (imaginaryFiniteRepresentationDifferential hU τ hτ
      (rootCompactGenerator («I» := IK) r hr₀) u) =
      Complex.I • originalCompactMatrixAction n c Z (F u) := by
  let _ := hU
  let e := (Module.finBasis ℂ U).equivFun
  let L := ((F.comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (orbit_hasDerivAt_zero hU τ hτ e r hr hr₀ u)
  have he : HasDerivAt (fun t ↦ F (τ (r t) u))
      (F (finiteOrbitDerivative hU τ u (rootCompactGenerator («I» := IK) r hr₀))) 0 := by
    simpa [L, Function.comp_def] using hd
  simp only [hF] at he
  have ha := nativeCompactCurve_orbit_hasDerivAt n γ hγ hγ₀ Z hZ c (F u)
  rw [imaginaryFiniteRepresentationDifferential_apply, map_smul]
  exact congrArg (fun v : V ↦ Complex.I • v) (he.unique ha)


end ClassicalFPP.SectionFour

