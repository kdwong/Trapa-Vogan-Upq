import SharedGK.Modules.Basic
import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.RationalTangent
import ClassicalFPP.ProductCoordinateTangent
import Mathlib.RingTheory.HopfAlgebra.Convolution

noncomputable section

open Langlands.LinearAlgebraicGroups WithConv
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

local notation "Functionals" => WithConv (B →ₗ[ℂ] ℂ)

private def scalarPoint (p : WithConv (B →ₐ[ℂ] ℂ)) : WithConv (B →ₐ[ℂ] B) :=
  toConv ((Algebra.ofId ℂ B).comp p.ofConv)

private theorem algConv_apply (p q : WithConv (B →ₐ[ℂ] B)) {a : B}
    (s : Coalgebra.Repr ℂ a (B × B)) :
    (p * q).ofConv a = ∑ i ∈ s.index, p.ofConv (s.left i) * q.ofConv (s.right i) := by
  change (toConv (p * q).ofConv.toLinearMap : WithConv (B →ₗ[ℂ] B)) a = _
  rw [AlgHom.toLinearMap_convMul, s.convMul_apply]
  rfl

private theorem comp_scalarPoint_mul (p : WithConv (B →ₐ[ℂ] ℂ))
    (q : WithConv (B →ₐ[ℂ] B)) (f : B →ₗ[ℂ] ℂ) :
    toConv (f.comp (scalarPoint p * q).ofConv.toLinearMap) =
      toConv p.ofConv.toLinearMap * toConv (f.comp q.ofConv.toLinearMap) := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro a
  let s := Coalgebra.Repr.arbitrary ℂ a
  change f ((scalarPoint p * q).ofConv a) =
    (toConv p.ofConv.toLinearMap * toConv (f.comp q.ofConv.toLinearMap) : Functionals) a
  rw [algConv_apply _ _ s, s.convMul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change f (algebraMap ℂ B (p.ofConv (s.left i)) * q.ofConv (s.right i)) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

private theorem comp_mul_scalarPoint (q : WithConv (B →ₐ[ℂ] B))
    (p : WithConv (B →ₐ[ℂ] ℂ)) (f : B →ₗ[ℂ] ℂ) :
    toConv (f.comp (q * scalarPoint p).ofConv.toLinearMap) =
      toConv (f.comp q.ofConv.toLinearMap) * toConv p.ofConv.toLinearMap := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro a
  let s := Coalgebra.Repr.arbitrary ℂ a
  change f ((q * scalarPoint p).ofConv a) =
    (toConv (f.comp q.ofConv.toLinearMap) * toConv p.ofConv.toLinearMap : Functionals) a
  rw [algConv_apply _ _ s, s.convMul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change f (q.ofConv (s.left i) * algebraMap ℂ B (p.ofConv (s.right i))) = _
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact mul_comm _ _

/-- Pullback of functions by conjugation by a complex algebraic point. -/
def pointConjugation (p : WithConv (B →ₐ[ℂ] ℂ)) : B →ₐ[ℂ] B :=
  (scalarPoint p * toConv (AlgHom.id ℂ B) * scalarPoint p⁻¹).ofConv

private theorem comp_pointConjugation (p : WithConv (B →ₐ[ℂ] ℂ)) (f : B →ₗ[ℂ] ℂ) :
    toConv (f.comp (pointConjugation p).toLinearMap) =
      toConv p.ofConv.toLinearMap * toConv f * toConv (p⁻¹).ofConv.toLinearMap := by
  rw [pointConjugation, comp_mul_scalarPoint, comp_scalarPoint_mul]
  exact congrArg
    (fun t : B →ₗ[ℂ] ℂ ↦ toConv p.ofConv.toLinearMap * toConv t * toConv (p⁻¹).ofConv.toLinearMap)
    (LinearMap.comp_id f)

theorem point_comp_pointConjugation (p q : WithConv (B →ₐ[ℂ] ℂ)) :
    toConv (q.ofConv.comp (pointConjugation p)) = p * q * p⁻¹ := by
  apply WithConv.ofConv_injective
  ext a
  have h := comp_pointConjugation p q.ofConv.toLinearMap
  rw [← AlgHom.toLinearMap_convMul, ← AlgHom.toLinearMap_convMul] at h
  exact congrArg (fun f : Functionals ↦ f.ofConv a) h

private theorem counit_pointConjugation (p : WithConv (B →ₐ[ℂ] ℂ)) (a : B) :
    Coalgebra.counit (R := ℂ) (pointConjugation p a) = Coalgebra.counit (R := ℂ) a := by
  have h := comp_pointConjugation p (Coalgebra.counit : B →ₗ[ℂ] ℂ)
  have hu : toConv (Coalgebra.counit : B →ₗ[ℂ] ℂ) = 1 := AlgHom.toLinearMap_convOne
  rw [hu, mul_one, ← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne, ← hu] at h
  exact congrArg (fun t : Functionals ↦ t.ofConv a) h

local instance : Algebra B ℂ := counitAlgebra ℂ B

private def conjugateIdentityDerivation (p : WithConv (B →ₐ[ℂ] ℂ)) (d : Derivation ℂ B ℂ) :
    Derivation ℂ B ℂ where
  toLinearMap := d.toLinearMap.comp (pointConjugation p).toLinearMap
  map_one_eq_zero' := by
    change d (pointConjugation p 1) = 0
    rw [map_one, d.map_one_eq_zero]
  leibniz' a b := by
    change d (pointConjugation p (a * b)) =
      Coalgebra.counit (R := ℂ) a * d (pointConjugation p b) +
        Coalgebra.counit (R := ℂ) b * d (pointConjugation p a)
    rw [map_mul, d.leibniz]
    change Coalgebra.counit (R := ℂ) (pointConjugation p a) * d (pointConjugation p b) +
      Coalgebra.counit (R := ℂ) (pointConjugation p b) * d (pointConjugation p a) = _
    rw [counit_pointConjugation, counit_pointConjugation]

/-- Conjugating an algebraic tangent vector by an algebraic point. -/
def conjugateTangent (p : WithConv (B →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ B) :
    AlgebraicGroupLieAlgebra ℂ B :=
  let e := identityDerivationEquivLeftInvariant ℂ B
  e (conjugateIdentityDerivation p (e.symm D))

/-- The tangent functional of the conjugate is the convolution conjugate of the original functional. -/
theorem tangentFunctional_conjugateTangent (p : WithConv (B →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    toConv (tangentFunctional B (conjugateTangent p D)) =
      toConv p.ofConv.toLinearMap * toConv (tangentFunctional B D) * toConv (p⁻¹).ofConv.toLinearMap := by
  let e := identityDerivationEquivLeftInvariant ℂ B
  have he := e.symm_apply_apply (conjugateIdentityDerivation p (e.symm D))
  exact (congrArg (fun d : Derivation ℂ B ℂ ↦ toConv d.toLinearMap) he).trans
    (comp_pointConjugation p (tangentFunctional B D))

/-- Differentiating conjugacy of two compact subgroup inclusions gives
the corresponding conjugacy of their tangent inclusions. -/
theorem coordinateTangentMap_conjugateInclusion
    {C E : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing E] [HopfAlgebra ℂ E]
    (hE : RationalComodule.AlgebraicPointsSeparate E)
    (k : WithConv (B →ₐ[ℂ] ℂ)) (r : B →ₐc[ℂ] C) (r' : B →ₐc[ℂ] E) (f : C →ₐc[ℂ] E)
    (h : ∀ q : E →ₐ[ℂ] ℂ, k * toConv (q.comp r'.toAlgHom) =
      toConv ((q.comp f.toAlgHom).comp r.toAlgHom) * k)
    (D : AlgebraicGroupLieAlgebra ℂ E) :
    coordinateTangentMap r (coordinateTangentMap f D) =
      conjugateTangent k (coordinateTangentMap r' D) := by
  have he : f.toAlgHom.comp r.toAlgHom = r'.toAlgHom.comp (pointConjugation k) := by
    apply AlgHom.ext
    intro x
    apply hE
    intro q
    have hq : toConv ((q.comp f.toAlgHom).comp r.toAlgHom) =
        k * toConv (q.comp r'.toAlgHom) * k⁻¹ := by
      have hq₁ := congrArg (fun p ↦ p * k⁻¹) (h q)
      simpa [mul_assoc] using hq₁.symm
    have hq₂ := comp_pointConjugation k (q.comp r'.toAlgHom).toLinearMap
    have hf := congrArg (fun p : WithConv (B →ₐ[ℂ] ℂ) ↦ toConv p.ofConv.toLinearMap) hq
    change (toConv ((q.comp f.toAlgHom).comp r.toAlgHom).toLinearMap : Functionals) =
      toConv ((k * toConv (q.comp r'.toAlgHom)) * k⁻¹).ofConv.toLinearMap at hf
    simp only [AlgHom.toLinearMap_convMul] at hf
    exact congrArg (fun p : Functionals ↦ p.ofConv x) (hf.trans hq₂.symm)
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional, coordinateTangentMap_functional]
  apply toConv_injective
  rw [tangentFunctional_conjugateTangent, coordinateTangentMap_functional, ← comp_pointConjugation]
  apply congrArg toConv
  ext x
  exact congrArg (tangentFunctional E D) (AlgHom.congr_fun he x)

namespace GKCoordinates

open TauCeti.Comodule RationalComodule

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (P : GKCoordinates B g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hcenter : LieAlgebra.center ℂ g = ⊥)

include hP hder hcenter in
/-- Evaluating the adjoint coaction at a point carries an included tangent
vector to the inclusion of the conjugate tangent vector. -/
theorem inclusion_conjugateTangent (p : WithConv (B →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ B) :
    atPoint p.ofConv P.adjoint (P.inclusion D) = P.inclusion (conjugateTangent p D) := by
  let _ := P.adjoint
  let ρ := CompactHecke.comoduleAction (C := B) g
  let d := toConv (tangentFunctional B D)
  let f := toConv p.ofConv.toLinearMap
  let g' := toConv (p⁻¹).ofConv.toLinearMap
  have hr : ρ (toConv (tangentFunctional B (conjugateTangent p D))) = ρ f * ρ d * ρ g' := by
    exact (congrArg ρ (tangentFunctional_conjugateTangent p D)).trans
      ((ρ.map_mul (f * d) g').trans (congrArg (· * ρ g') (ρ.map_mul f d)))
  have he (y : g) :
      ⁅P.inclusion (conjugateTangent p D), atPoint p.ofConv P.adjoint y⁆ =
        atPoint p.ofConv P.adjoint ⁅P.inclusion D, y⁆ := by
    have hv := LinearMap.congr_fun hr (atPoint p.ofConv P.adjoint y)
    change coactComponent (tangentFunctional B (conjugateTangent p D)) (atPoint p.ofConv P.adjoint y) =
      atPoint p.ofConv P.adjoint (coactComponent (tangentFunctional B D)
        (atPoint (p⁻¹).ofConv P.adjoint (atPoint p.ofConv P.adjoint y))) at hv
    rw [← atPoint_convMul P.adjoint p⁻¹ p, inv_mul_cancel, atPoint_convOne, hder, hder] at hv
    exact hv
  apply LieDerivation.injective_ad_of_center_eq_bot (R := ℂ) hcenter
  ext x
  let E := atPointLieEquiv p.ofConv P.adjoint hP
  have hE (z : g) : E z = atPoint p.ofConv P.adjoint z :=
    atPointLieEquiv_apply p.ofConv P.adjoint hP z
  obtain ⟨y, rfl⟩ := E.surjective x
  have had (z w : g) : LieDerivation.ad ℂ g z w = ⁅z, w⁆ :=
    (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℂ) z) w).trans
      (LieAlgebra.ad_apply ℂ g z w)
  rw [had, had]
  change ⁅atPoint p.ofConv P.adjoint (P.inclusion D), E y⁆ =
    ⁅P.inclusion (conjugateTangent p D), E y⁆
  calc
    _ = ⁅E (P.inclusion D), E y⁆ := congrArg (fun z ↦ ⁅z, E y⁆) (hE _).symm
    _ = E ⁅P.inclusion D, y⁆ := (E.map_lie _ _).symm
    _ = atPoint p.ofConv P.adjoint ⁅P.inclusion D, y⁆ := hE _
    _ = ⁅P.inclusion (conjugateTangent p D), atPoint p.ofConv P.adjoint y⁆ := (he y).symm
    _ = _ := congrArg (fun z ↦ ⁅P.inclusion (conjugateTangent p D), z⁆) (hE y).symm

end GKCoordinates

end ClassicalFPP
