import ClassicalFPP.RationalTangentJordan
import ClassicalFPP.RegularHomTranslation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.DirectSum.Decomposition

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 900000

open Langlands.LinearAlgebraicGroups Module TauCeti.Comodule WithConv
open scoped DirectSum

namespace ClassicalFPP.RationalComodule

universe u v

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  {R : Type v} [CommRing R] [Algebra ℂ R]
  (D : AlgebraicGroupLieAlgebra ℂ B)

private abbrev tangentEigenspace (a : ℂ) : Submodule ℂ B :=
  Module.End.eigenspace (D.val.toLinearMap : Module.End ℂ B) a

private theorem derivation_mul_mem_eigenspace {a b : ℂ} {x y : B}
    (hx : x ∈ (tangentEigenspace D) a) (hy : y ∈ (tangentEigenspace D) b) : x * y ∈ (tangentEigenspace D) (a + b) := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  change D.val x = a • x at hx
  change D.val y = b • y at hy
  change D.val (x * y) = (a + b) • (x * y)
  rw [D.val.leibniz, hx, hy, add_smul]
  change x * (b • y) + y * (a • x) = a • (x * y) + b • (x * y)
  rw [mul_smul_comm, mul_smul_comm, mul_comm y x, add_comm]

variable (hD : (⨆ a : ℂ, tangentEigenspace (B := B) D a) = (⊤ : Submodule ℂ B))

private def eigenspaceDecomposition (h : (⨆ a : ℂ, (tangentEigenspace D) a) = ⊤) : DirectSum.Decomposition (tangentEigenspace D) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.eigenspaces_iSupIndep D.val.toLinearMap) h).chooseDecomposition

private def eigenspaceEvaluation (h : (⨆ a : ℂ, (tangentEigenspace D) a) = ⊤) (c : ℂ → R) : B →ₗ[ℂ] R := by
  letI := eigenspaceDecomposition D h
  let ε : B →ₗ[ℂ] ℂ := Coalgebra.counit
  exact (DirectSum.toModule ℂ ℂ R
    (fun a ↦ (LinearMap.mulRight ℂ (c a)).comp
      ((Algebra.linearMap ℂ R).comp (ε.comp ((tangentEigenspace D) a).subtype)))).comp
    (DirectSum.decomposeLinearEquiv (tangentEigenspace D)).toLinearMap

private theorem eigenspaceEvaluation_apply (h : (⨆ a : ℂ, (tangentEigenspace D) a) = ⊤)
    (c : ℂ → R) {a : ℂ} {x : B} (hx : x ∈ (tangentEigenspace D) a) :
    eigenspaceEvaluation D h c x = algebraMap ℂ R (Coalgebra.counit (R := ℂ) x) * c a := by
  letI := eigenspaceDecomposition D h
  let w : (tangentEigenspace D) a := ⟨x, hx⟩
  change (DirectSum.toModule ℂ ℂ R _)
    (DirectSum.decomposeLinearEquiv (tangentEigenspace D) (w : B)) = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]
  change (DirectSum.toModule ℂ ℂ R _) (DirectSum.lof ℂ ℂ (fun a ↦ ↥((tangentEigenspace D) a)) a w) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- If the invariant derivation is diagonalizable and its weights lie in an
additive subgroup, evaluating a multiplicative character of that subgroup
gives a point of the original affine group with values in any complex algebra. -/
def pointOfSemisimpleTangentCharacter (h : (⨆ a : ℂ, (tangentEigenspace D) a) = ⊤) (Λ : AddSubgroup ℂ)
    (hΛ : ∀ a : ℂ, (tangentEigenspace D) a ≠ ⊥ → a ∈ Λ)
    (χ : Multiplicative Λ →* R) : B →ₐ[ℂ] R := by
  classical
  let c (a : ℂ) : R := if h : a ∈ Λ then χ (Multiplicative.ofAdd ⟨a, h⟩) else 1
  let f := eigenspaceEvaluation D h c
  have hzero : c 0 = 1 := by
    change (if h₀ : 0 ∈ Λ then χ (Multiplicative.ofAdd ⟨0, h₀⟩) else 1) = 1
    rw [dif_pos Λ.zero_mem]
    exact χ.map_one
  have hf (a : ℂ) (x : B) (hx : x ∈ (tangentEigenspace D) a) :=
    eigenspaceEvaluation_apply (D := D) h c hx
  have hscalar (a : ℂ) : f (algebraMap ℂ B a) = algebraMap ℂ R a := by
    have hmem : algebraMap ℂ B a ∈ (tangentEigenspace D) 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      exact D.val.map_algebraMap a
    rw [hf 0 _ hmem, hzero, mul_one]
    exact congrArg (algebraMap ℂ R) ((Bialgebra.counitAlgHom ℂ B).commutes a)
  have hmul (x y : B) : f (x * y) = f x * f y := by
    let M : ℂ → Submodule ℂ B := tangentEigenspace D
    have hx : x ∈ ⨆ a, M a := h.symm ▸ Submodule.mem_top
    have hy : y ∈ ⨆ a, M a := h.symm ▸ Submodule.mem_top
    revert y
    refine Submodule.iSup_induction M
      (motive := fun x ↦ ∀ y ∈ ⨆ a, M a, f (x * y) = f x * f y) hx ?_ ?_ ?_
    · intro a x hx y hy
      refine Submodule.iSup_induction M
        (motive := fun y ↦ f (x * y) = f x * f y) hy ?_ ?_ ?_
      · intro b y hy
        by_cases hx0 : x = 0
        · simp [hx0]
        by_cases hy0 : y = 0
        · simp [hy0]
        have ha := hΛ a (fun hz ↦ hx0 ((Submodule.mem_bot ℂ).mp (hz ▸ hx)))
        have hb := hΛ b (fun hz ↦ hy0 ((Submodule.mem_bot ℂ).mp (hz ▸ hy)))
        have hc : c (a + b) = c a * c b := by
          simp only [c, dif_pos ha, dif_pos hb, dif_pos (Λ.add_mem ha hb)]
          exact χ.map_mul (Multiplicative.ofAdd ⟨a, ha⟩) (Multiplicative.ofAdd ⟨b, hb⟩)
        rw [hf (a + b) _ (derivation_mul_mem_eigenspace D hx hy), hf a x hx, hf b y hy,
          Bialgebra.counit_mul, map_mul, hc]
        ring
      · simp
      · intro y z hy hz
        simp only [mul_add, map_add, hy, hz]
    · intro y _
      simp
    · intro x z hx hz y hy
      simp only [add_mul, map_add, hx y hy, hz y hy]
  exact
    { toFun := f
      map_one' := by simpa only [map_one] using hscalar 1
      map_zero' := f.map_zero
      map_mul' := hmul
      map_add' := f.map_add
      commutes' := hscalar }

include hD in
theorem pointOfSemisimpleTangentCharacter_apply
    (Λ : AddSubgroup ℂ) (hΛ : ∀ a : ℂ, (tangentEigenspace D) a ≠ ⊥ → a ∈ Λ)
    (χ : Multiplicative Λ →* R) {a : ℂ} (ha : a ∈ Λ) {x : B} (hx : x ∈ (tangentEigenspace D) a) :
    pointOfSemisimpleTangentCharacter D hD Λ hΛ χ x =
      algebraMap ℂ R (Coalgebra.counit (R := ℂ) x) * χ (Multiplicative.ofAdd ⟨a, ha⟩) := by
  classical
  let c (b : ℂ) : R := if hb : b ∈ Λ then χ (Multiplicative.ofAdd ⟨b, hb⟩) else 1
  have hc : c a = χ (Multiplicative.ofAdd ⟨a, ha⟩) := dif_pos ha
  calc
    pointOfSemisimpleTangentCharacter D hD Λ hΛ χ x =
        eigenspaceEvaluation D hD c x := rfl
    _ = algebraMap ℂ R (Coalgebra.counit (R := ℂ) x) * c a :=
      eigenspaceEvaluation_apply D hD c hx
    _ = _ := congrArg (fun z ↦ algebraMap ℂ R (Coalgebra.counit (R := ℂ) x) * z) hc

private theorem regular_differential_eq (x : B) : lieAction B D x = (D.val.toLinearMap : Module.End ℂ B) x :=
  congrArg (fun d : Derivation ℂ B B ↦ d x)
    (extend_evaluateDerivationAtIdentity ℂ B D.val D.property)

include hD in
/-- In a rational representation, the point obtained from a character
acts on a tangent eigenvector by the value of that character. -/
theorem atPoint_ofSemisimpleTangentCharacter
    {W : Type u} [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
    (Λ : AddSubgroup ℂ) (hΛ : ∀ a : ℂ, (tangentEigenspace D) a ≠ ⊥ → a ∈ Λ)
    (χ : Multiplicative Λ →* ℂ) {a : ℂ} (ha : a ∈ Λ)
    {w : W} (hw : lieAction W D w = a • w) :
    atPoint (pointOfSemisimpleTangentCharacter D hD Λ hΛ χ) inferInstance w =
      χ (Multiplicative.ofAdd ⟨a, ha⟩) • w := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let c := matrixCoefficientHom (B := B) φ
  have hc : c w ∈ (tangentEigenspace D) a := by
    apply Module.End.mem_eigenspace_iff.mpr
    change (D.val.toLinearMap : Module.End ℂ B) (c w) = a • c w
    calc
      _ = lieAction B D (c w) := (regular_differential_eq D (c w)).symm
      _ = c (lieAction W D w) := differential_natural D c w
      _ = c (a • w) := congrArg (fun v : W ↦ c v) hw
      _ = _ := c.toLinearMap.map_smul a w
  rw [map_sub, map_smul, ← matrixCoefficient_atPoint
    (inferInstance : TauCeti.Comodule ℂ B W)
    (toConv (pointOfSemisimpleTangentCharacter D hD Λ hΛ χ)) φ w]
  change pointOfSemisimpleTangentCharacter D hD Λ hΛ χ (c w) -
    χ (Multiplicative.ofAdd ⟨a, ha⟩) • φ w = 0
  rw [pointOfSemisimpleTangentCharacter_apply D hD Λ hΛ χ ha hc,
    show Coalgebra.counit (R := ℂ) (c w) = φ w from counit_matrixCoefficient φ w,
    Algebra.algebraMap_self_apply, smul_eq_mul, mul_comm (φ w), sub_self]

/-- The action of a semisimple tangent in one faithful differentiated
representation supplies the weight decomposition of the coordinate algebra. -/
theorem regular_eigenspaces_span_of_detecting_representation
    {W : Type u} [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
    (hi : Function.Injective (lieAction (B := B) W))
    (h : (⨆ a : ℂ, (lieAction W D).eigenspace a) = ⊤) :
    (⨆ a : ℂ, (tangentEigenspace D) a) = ⊤ := by
  have he : lieAction B D = (D.val.toLinearMap : Module.End ℂ B) := LinearMap.ext (regular_differential_eq D)
  change (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤
  rw [← he]
  exact tangent_eigenspaces_span_of_detecting_representation hi D h

/-- The complex exponential defines a character of the additive group
of tangent eigenvalues. -/
def tangentExponentialCharacter (t : ℂ) : Multiplicative (⊤ : AddSubgroup ℂ) →* ℂ where
  toFun a := Complex.exp (t * ((Multiplicative.toAdd a : (⊤ : AddSubgroup ℂ)) : ℂ))
  map_one' := by simp
  map_mul' a b := by
    change Complex.exp (t * (((Multiplicative.toAdd a : (⊤ : AddSubgroup ℂ)) : ℂ) +
      ((Multiplicative.toAdd b : (⊤ : AddSubgroup ℂ)) : ℂ))) = _
    rw [mul_add, Complex.exp_add]

/-- Exponential points of a semisimple tangent are defined in the
original coordinate algebra, even beyond finite type. -/
def semisimpleTangentExponential (h : (⨆ a : ℂ, (tangentEigenspace D) a) = ⊤) (t : ℂ) : B →ₐ[ℂ] ℂ :=
  pointOfSemisimpleTangentCharacter D h ⊤ (fun _ _ ↦ by simp)
    (tangentExponentialCharacter t)

include hD in
theorem atPoint_semisimpleTangentExponential
    {W : Type u} [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
    (t a : ℂ) {w : W} (hw : lieAction W D w = a • w) :
    atPoint (semisimpleTangentExponential D hD t) inferInstance w = Complex.exp (t * a) • w :=
  atPoint_ofSemisimpleTangentCharacter D hD ⊤ (fun _ _ ↦ by simp)
    (tangentExponentialCharacter t) (show a ∈ (⊤ : AddSubgroup ℂ) from by simp) hw

include hD in
/-- The exponential point has the specified tangent at the identity. -/
theorem hasDerivAt_semisimpleTangentExponential (x : B) :
    HasDerivAt (fun t : ℂ ↦ semisimpleTangentExponential D hD t x)
      (tangentFunctional B D x) 0 := by
  have hx : x ∈ ⨆ a : ℂ, (tangentEigenspace D) a := hD.symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction ((tangentEigenspace D)) (motive := fun x ↦
    HasDerivAt (fun t : ℂ ↦ semisimpleTangentExponential D hD t x)
      (tangentFunctional B D x) 0) hx ?_ ?_ ?_
  · intro a x hx
    have hx' : D.val x = a • x := Module.End.mem_eigenspace_iff.mp hx
    have hvalue (t : ℂ) : semisimpleTangentExponential D hD t x =
        Coalgebra.counit (R := ℂ) x * Complex.exp (t * a) := by
      have ha : a ∈ (⊤ : AddSubgroup ℂ) := by simp
      have hχ := pointOfSemisimpleTangentCharacter_apply D hD ⊤
        (fun _ _ ↦ by simp) (tangentExponentialCharacter t) ha hx
      change semisimpleTangentExponential D hD t x =
        algebraMap ℂ ℂ (Coalgebra.counit (R := ℂ) x) * Complex.exp (t * a) at hχ
      simpa only [Algebra.algebraMap_self_apply] using hχ
    simp only [hvalue]
    have hm := (hasDerivAt_id' (x := (0 : ℂ))).mul_const a
    have h := ((Complex.hasDerivAt_exp ((0 : ℂ) * a)).comp 0 hm).const_mul
      (Coalgebra.counit (R := ℂ) x)
    change HasDerivAt _ (Coalgebra.counit (R := ℂ) (D.val x)) 0
    simpa [hx', smul_eq_mul, mul_comm] using h
  · simpa only [map_zero] using hasDerivAt_const (x := (0 : ℂ)) (c := (0 : ℂ))
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy

include hD in
/-- A function vanishing at all complex points continues to vanish after
application of a diagonalizable invariant derivation. -/
theorem derivation_eval_eq_zero_of_semisimple_of_forall_eval_eq_zero
    (x : B) (hx : ∀ p : B →ₐ[ℂ] ℂ, p x = 0) (p : B →ₐ[ℂ] ℂ) :
    p (D.val x) = 0 := by
  let P := toConv p
  let y := leftTranslation P x
  have hcurve : (fun t : ℂ ↦ semisimpleTangentExponential D hD t y) = fun _ ↦ 0 := by
    funext t
    let Q := toConv (semisimpleTangentExponential D hD t)
    change Q.ofConv (leftTranslation P x) = 0
    rw [leftTranslation_eval]
    exact hx (P * Q).ofConv
  have hder := hasDerivAt_semisimpleTangentExponential D hD y
  rw [hcurve] at hder
  have ht : tangentFunctional B D y = 0 :=
    hder.unique (hasDerivAt_const (x := (0 : ℂ)) (c := (0 : ℂ)))
  have he : tangentFunctional B D y = p (D.val x) := by
    have hF : D.val x =
        LinearMap.tensorComponent (tangentFunctional B D) (Coalgebra.comul (R := ℂ) x) :=
      (regular_differential_eq D x).symm
    rw [hF]
    change tangentFunctional B D (LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.comm ℂ B B (Coalgebra.comul (R := ℂ) x))) = _
    induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [LinearMap.tensorComponent_tmul, smul_eq_mul, mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  exact he.symm.trans ht

end ClassicalFPP.RationalComodule
