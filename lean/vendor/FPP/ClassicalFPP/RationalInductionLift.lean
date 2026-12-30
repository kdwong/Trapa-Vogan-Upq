import ClassicalFPP.RationalInducedPair
import ClassicalFPP.EnvelopingActionCoaction
import SharedGK.Subquotients.Multiplicities
import ClassicalFPP.PairKernels
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

noncomputable section

open scoped TensorProduct
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [R : P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "iU" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "Ind" => pairModule H P Q Z hP hi hinc hder
local notation "jZ" => compactLieInducedGenerator H Z.action
local notation "Rel" => compactLieInductionRelations H Z.action

private abbrev quotient : U ⊗[ℂ] Z.V →ₗ[ℂ] (Ind).V :=
  (Rel).mkQ.restrictScalars ℂ

theorem pairModule_coaction :
    (Ind).coaction = pairCoaction H P Q Z hP hi :=
  R.action_injective (Representations.action_coaction (Ind))

private theorem generator_colinear :
    (jZ).rTensor B ∘ₗ Z.coact = (Ind).coact.comp jZ := by
  unfold Representations.coact
  rw [pairModule_coaction]
  exact generator_rational H Z.action P.adjoint hP Q.adjoint Z.coaction hi (inducing_covariance H Q Z)

private theorem quotient_tmul (u : U) (z : Z.V) :
    quotient H P Q Z hP hi hinc hder (u ⊗ₜ[ℂ] z) = u • jZ z := by
  change (Rel).mkQ (u ⊗ₜ[ℂ] z) = u • (Rel).mkQ ((1 : U) ⊗ₜ[ℂ] z)
  rw [← (Rel).mkQ.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable (Y : Representations.{u} P)

/-- An equivariant map from the inducing module extends to the induced algebraic joint module. -/
theorem exists_pairInducedLift (f : Z.V →ₗ[ℂ] Y.V)
    (hLie : ∀ (x : H) (v : Z.V), f (Z.action x v) = Y.action (x : g) (f v))
    (hRat : f.rTensor B ∘ₗ Z.coact = Y.coact ∘ₗ f) :
    ∃ F : Ind ⟶ Y, ∀ v, Representations.linearMap F (jZ v) = f v := by
  let ρ := UniversalEnvelopingAlgebra.lift ℂ Y.action
  let J : U ⊗[ℂ] Z.V →ₗ[ℂ] Y.V := (TensorProduct.lift ρ.toLinearMap).comp (TensorProduct.map LinearMap.id f)
  have hJ (u : U) (z : Z.V) : J (u ⊗ₜ[ℂ] z) = ρ u (f z) := rfl
  have hK : (Rel).restrictScalars ℂ ≤ LinearMap.ker J := by
    apply relations_le_ker_of_balanced
    intro u x z
    rw [hJ, hJ, map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply, hLie]
  let L : compactLieInducedModule H Z.action →ₗ[ℂ] Y.V := ((Rel).restrictScalars ℂ).liftQ J hK
  have hcov : ∀ x v, Y.coact (Y.action x v) = (TensorProduct.lift Y.action.toLinearMap).rTensor B
      (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] Y.coact v)) := by
    let _ := P.adjoint
    let _ := Y.coaction
    let _ := tensor ℂ B g Y.V
    obtain ⟨a, ha⟩ := Y.covariance
    intro x v
    have he := (a.map_coact_apply (x ⊗ₜ[ℂ] v)).symm
    change Y.coact (a.toLinearMap (x ⊗ₜ[ℂ] v)) =
      a.toLinearMap.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] Y.coact v)) at he
    rwa [ha] at he
  have hRatL : L.rTensor B ∘ₗ (Ind).coact = Y.coact ∘ₗ L := by
    unfold Representations.coact
    rw [pairModule_coaction]
    let _ := EnvelopingCoaction.comodule P.adjoint hP
    let _ := Z.coaction
    let _ := Y.coaction
    let _ : TauCeti.Comodule ℂ B (compactLieInducedModule H Z.action) := pairCoaction H P Q Z hP hi
    let _ := tensor ℂ B U Z.V
    let _ := tensor ℂ B U Y.V
    let q := quotientHom H Z.action P.adjoint hP Q.adjoint Z.coaction hi (inducing_covariance H Q Z)
    let A : Hom ℂ B (U ⊗[ℂ] Y.V) Y.V :=
      ⟨TensorProduct.lift ρ.toLinearMap, EnvelopingCoaction.action_rational P.adjoint hP Y.coaction Y.action hcov⟩
    let G := A.comp (Hom.tensorMap (Hom.id ℂ B U) (⟨f, hRat⟩ : Hom ℂ B Z.V Y.V))
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := (Rel).mkQ_surjective x
    change L.rTensor B (coact (C := B) (q w)) = Y.coact (L (q w))
    rw [← q.map_coact_apply]
    change L.rTensor B (q.toLinearMap.rTensor B (coact (C := B) w)) = _
    rw [← LinearMap.rTensor_comp_apply, show L.comp q.toLinearMap = G.toLinearMap from rfl]
    exact G.map_coact_apply w
  have hLieL : ∀ (x : g) (v : (Ind).V), L ((Ind).action x v) = Y.action x (L v) := by
    intro x y
    obtain ⟨w, rfl⟩ := (Rel).mkQ_surjective y
    change L (iU x • (Rel).mkQ w) = Y.action x (L ((Rel).mkQ w))
    rw [← (Rel).mkQ.map_smul]
    change J (iU x • w) = Y.action x (J w)
    induction w using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul u z =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hJ, hJ, map_mul, Module.End.mul_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply]
  let F : Ind ⟶ Y := Representations.ofMap (X := Ind) (Y := Y) L (by
    refine ⟨hLieL, ?_⟩
    change Y.coact ∘ₗ L = (L.rTensor B) ∘ₗ (Ind).coact
    exact hRatL.symm)
  refine ⟨F, fun v ↦ ?_⟩
  change J ((1 : U) ⊗ₜ[ℂ] v) = f v
  rw [hJ, map_one, Module.End.one_apply]

include hinc in
/-- If the smaller Lie algebra is the full differentiated compact action, then colinearity already
implies compatibility with its Lie algebra action. -/
theorem inducingLieIntertwines_of_colinear (hQ : Function.Surjective Q.inclusion)
    (f : Z.V →ₗ[ℂ] Y.V) (hRat : f.rTensor B ∘ₗ Z.coact = Y.coact ∘ₗ f) (x : H) (v : Z.V) :
    f (Z.action x v) = Y.action (x : g) (f v) := by
  obtain ⟨D, rfl⟩ := hQ x
  let _ := Z.coaction
  let _ := Y.coaction
  have he := (RationalComodule.differential_natural D (⟨f, hRat⟩ : Hom ℂ B Z.V Y.V) v).symm
  rw [show (Q.inclusion D : g) = P.inclusion D from DFunLike.congr_fun hinc D]
  exact (congrArg f (LinearMap.congr_fun (Z.differential D) v)).trans
    (he.trans (LinearMap.congr_fun (Y.differential D) (f v)).symm)

section Projectivity

/-- A morphism out of algebraic induction is determined on the inducing vectors. -/
theorem pairInduced_hom_ext {F G : Ind ⟶ Y}
    (h : ∀ v, Representations.linearMap F (jZ v) = Representations.linearMap G (jZ v)) : F = G := by
  let ρ := UniversalEnvelopingAlgebra.lift ℂ Y.action
  let LM (M : Ind ⟶ Y) : compactLieInducedModule H Z.action →ₗ[ℂ] Y.V := Representations.linearMap M
  have env (M : Ind ⟶ Y) (a : U) (x : compactLieInducedModule H Z.action) :
      LM M (a • x) = ρ a (LM M x) := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x with
    | «ι» t =>
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      exact (Representations.morphism_intertwines M).1 t x
    | algebraMap k =>
      rw [IsScalarTower.algebraMap_smul, ρ.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, map_smul]
    | add a b ha hb =>
      simp only [add_smul, map_add, LinearMap.add_apply, ha, hb]
    | mul a b ha hb =>
      rw [mul_smul, ha, hb, map_mul, Module.End.mul_apply]
  let q := quotient H P Q Z hP hi hinc hder
  have he : (Representations.linearMap F).comp q = (Representations.linearMap G).comp q := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, q, quotient_tmul]
    exact (env F u (jZ v)).trans ((congrArg (ρ u) (h v)).trans (env G u (jZ v)).symm)
  apply Representations.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := (Rel).mkQ_surjective x
  exact LinearMap.congr_fun he w

/-- Frobenius reciprocity for induction from the full compact Lie algebra and group. -/
def pairInducedHomEquiv (hQ : Function.Surjective Q.inclusion) :
    letI := Z.coaction
    letI := Y.coaction
    (Ind ⟶ Y) ≃ₗ[ℂ] Hom ℂ B Z.V Y.V := by
  letI := Z.coaction
  letI := Y.coaction
  letI := (Ind).coaction
  let j : Hom ℂ B Z.V (Ind).V := ⟨jZ, generator_colinear H P Q Z hP hi hinc hder⟩
  let L : (Ind ⟶ Y) →ₗ[ℂ] Hom ℂ B Z.V Y.V :=
    { toFun := fun F ↦
        (⟨Representations.linearMap F, (Representations.morphism_intertwines F).2.symm⟩ :
          Hom ℂ B (Ind).V Y.V).comp j
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro F G h
    exact pairInduced_hom_ext H P Q Z hP hi hinc hder Y (fun v ↦ DFunLike.congr_fun h v)
  · intro f
    obtain ⟨F, hF⟩ := exists_pairInducedLift H P Q Z hP hi hinc hder Y f.toLinearMap
      (inducingLieIntertwines_of_colinear H P Q Z hinc Y hQ f.toLinearMap f.map_coact) f.map_coact
    exact ⟨F, Hom.ext hF⟩

@[simp] theorem pairInducedHomEquiv_apply (hQ : Function.Surjective Q.inclusion)
    (F : Ind ⟶ Y) (w : Z.V) :
    (pairInducedHomEquiv H P Q Z hP hi hinc hder Y hQ F) w =
      Representations.linearMap F (jZ w) := rfl

omit Y in
/-- Induction from the full compact Lie algebra takes a finite-dimensional rational module
to a projective algebraic joint module when the compact group is linearly reductive. -/
theorem pairInduced_projective (hQ : Function.Surjective Q.inclusion)
    (hred : RationalComodule.IsLinearlyReductive.{u} B) [FiniteDimensional ℂ Z.V] :
    Projective Ind := by
  constructor
  intro Y W F p hp
  let _ := Z.coaction
  let _ := Y.coaction
  let _ := W.coaction
  let _ := (Ind).coaction
  let j : Hom ℂ B Z.V (Ind).V := ⟨jZ, generator_colinear H P Q Z hP hi hinc hder⟩
  let f : Hom ℂ B (Ind).V W.V := ⟨Representations.linearMap F, (Representations.morphism_intertwines F).2.symm⟩
  let e : Hom ℂ B Y.V W.V := ⟨Representations.linearMap p, (Representations.morphism_intertwines p).2.symm⟩
  obtain ⟨ℓ, hℓ⟩ := RationalComodule.postcompose_surjective hred e
    (Representations.surjective_of_epi p) (f.comp j)
  obtain ⟨L, hL⟩ := exists_pairInducedLift H P Q Z hP hi hinc hder Y ℓ.toLinearMap
    (inducingLieIntertwines_of_colinear H P Q Z hinc Y hQ ℓ.toLinearMap ℓ.map_coact) ℓ.map_coact
  refine ⟨L, pairInduced_hom_ext H P Q Z hP hi hinc hder W ?_⟩
  intro v
  change Representations.linearMap p (Representations.linearMap L (jZ v)) = Representations.linearMap F (jZ v)
  rw [hL]
  exact DFunLike.congr_fun hℓ v

end Projectivity

end ClassicalFPP.RationalInduction
