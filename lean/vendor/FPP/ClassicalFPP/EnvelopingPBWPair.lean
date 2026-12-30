import ClassicalFPP.EnvelopingActionAlong
import ClassicalFPP.RationalTangent
import ClassicalFPP.PairSubquotients
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic

noncomputable section

open CategoryTheory LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates A g) [R : P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "F" => pbwFiltration ℂ g
local notation "c" => EnvelopingCoaction.comodule P.adjoint hP

private def envelopingPointHom (p : A →ₐ[ℂ] ℂ) : U →ₐ[ℂ] U :=
  (Algebra.TensorProduct.rid ℂ ℂ U).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ U) p).comp
      (EnvelopingCoaction.algebraMap P.adjoint hP))

private theorem envelopingPointHom_apply (p : A →ₐ[ℂ] ℂ) (a : U) :
    envelopingPointHom P hP p a = atPoint p c a := by
  change (Algebra.TensorProduct.rid ℂ ℂ U)
      (Algebra.TensorProduct.map (AlgHom.id ℂ U) p ((c).coact a)) =
    LinearMap.tensorComponent p.toLinearMap ((c).coact a)
  generalize (c).coact a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul,
      LinearMap.tensorComponent_tmul]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem envelopingPointHom_ι (p : A →ₐ[ℂ] ℂ) (x : g) :
    envelopingPointHom P hP p (ι x) = ι (atPoint p P.adjoint x) := by
  rw [envelopingPointHom_apply]
  change LinearMap.tensorComponent p.toLinearMap (EnvelopingCoaction.algebraMap P.adjoint hP (ι x)) =
    (ι : g →ₗ⁅ℂ⁆ U).toLinearMap (LinearMap.tensorComponent p.toLinearMap (P.adjoint.coact x))
  rw [EnvelopingCoaction.algebraMap_ι]
  exact LinearMap.tensorComponent_map p.toLinearMap (ι : g →ₗ⁅ℂ⁆ U).toLinearMap LinearMap.id _

/-- A finite step of the PBW filtration carries its actual adjoint
rational coaction. -/
def envelopingPBWSubcomodule (hA : AlgebraicPointsSeparate A) (n : ℕ) :
    letI := c
    TauCeti.Subcomodule ℂ A U := by
  apply subcomoduleOfAlgebraicPoints hA c (F n)
  intro p a ha
  let f := envelopingPointHom P hP p
  let I := LinearMap.range (ι : g →ₗ⁅ℂ⁆ U).toLinearMap
  have hr : I.map f.toLinearMap ≤ I := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨atPoint p P.adjoint x, (envelopingPointHom_ι P hP p x).symm⟩
  have h₁ : (1 ⊔ I : Submodule ℂ U).map f.toLinearMap ≤ 1 ⊔ I := by
    rw [Submodule.map_sup, Submodule.map_one]
    exact sup_le_sup_left hr _
  rw [← envelopingPointHom_apply]
  have hm : (F n).map f.toLinearMap ≤ F n := by
    rw [pbwFiltration_eq_pow, Submodule.map_pow]
    exact pow_le_pow_left' h₁ n
  exact hm ⟨a, ha, rfl⟩

/-- A fixed PBW step is finite dimensional when the Lie algebra is. -/
theorem envelopingPBWSubcomodule_finite (hA : AlgebraicPointsSeparate A)
    [FiniteDimensional ℂ g] (n : ℕ) : FiniteDimensional ℂ (envelopingPBWSubcomodule P hP hA n) := by
  change Module.Finite ℂ (F n)
  apply Module.Finite.iff_fg.mpr
  rw [pbwFiltration_eq_pow]
  apply Submodule.FG.pow
  apply Submodule.FG.sup
  · rw [Submodule.one_eq_span]
    exact Submodule.fg_span_singleton _
  · exact Module.Finite.iff_fg.mp (Module.Finite.range (ι : g →ₗ⁅ℂ⁆ U).toLinearMap)

/-- Inner commutators with Lie generators preserve each PBW step. -/
theorem envelopingAdjoint_mem_pbw (x : g) (n : ℕ) (a : U) (ha : a ∈ F n) :
    (ι x : U) * a - a * ι x ∈ F n := by
  let d : U →ₗ[ℂ] U := LieAlgebra.ad ℂ U (ι x)
  change d a ∈ F n
  have hword (l : List g) : d (l.map (fun y ↦ (ι y : U))).prod ∈ F l.length := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      change (ι x : U) * 1 - 1 * ι x ∈ F _
      rw [mul_one, one_mul, sub_self]
      exact Submodule.zero_mem _
    | cons y l ih =>
      let b := (l.map (fun y ↦ (ι y : U))).prod
      change d (ι y * b) ∈ F (l.length + 1)
      have he : d (ι y * b) = (ι ⁅x, y⁆ : U) * b + ι y * d b := by
        change (ι x : U) * (ι y * b) - (ι y * b) * ι x =
          ι ⁅x, y⁆ * b + ι y * (ι x * b - b * ι x)
        rw [LieHom.map_lie, Ring.lie_def]
        noncomm_ring
      rw [he]
      apply Submodule.add_mem
      · rw [Nat.add_comm]
        exact mul_mem_pbwFiltration ℂ g (ι_mem_pbwFiltration_one ℂ g ⁅x, y⁆)
          (prod_map_ι_mem_pbwFiltration ℂ g (l := l) le_rfl)
      · rw [Nat.add_comm]
        exact mul_mem_pbwFiltration ℂ g (ι_mem_pbwFiltration_one ℂ g y) ih
  have hle : F n ≤ (F n).comap d :=
    (pbwFiltration_le_iff ℂ g).mpr fun l hl ↦ pbwFiltration_mono ℂ g hl (hword l)
  exact hle ha

variable (hA : AlgebraicPointsSeparate A)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A D) x = ⁅P.inclusion D, x⁆)

/-- The finite PBW coefficient, with the commutator Lie action and the
adjoint rational coaction. -/
def envelopingPBWPair (n : ℕ) : Representations.{u} P := by
  letI := c
  let S := envelopingPBWSubcomodule P hP hA n
  let a := (LieAlgebra.ad ℂ U).comp (ι : g →ₗ⁅ℂ⁆ U)
  refine ofStableSubcomodule a S
    (fun x v hv ↦ envelopingAdjoint_mem_pbw x n v hv) ?_ ?_
  · intro D v _
    exact (EnvelopingCoaction.differential_adjoint P.adjoint hP D (P.inclusion D) (hder D) v).symm
  · letI := P.adjoint
    letI := TauCeti.Comodule.tensor ℂ A g U
    refine ⟨⟨TensorProduct.lift a.toLinearMap, ?_⟩, rfl⟩
    apply colinear_of_algebraicPoints hA
    intro p v
    have he : (TensorProduct.lift a.toLinearMap).comp (atPoint p (inferInstance :
        TauCeti.Comodule ℂ A (g ⊗[ℂ] U))) =
        (atPoint p c).comp (TensorProduct.lift a.toLinearMap) := by
      apply TensorProduct.ext'
      intro x u
      rw [LinearMap.comp_apply, atPoint_tensor p P.adjoint c,
        TensorProduct.lift.tmul, LinearMap.comp_apply, TensorProduct.lift.tmul]
      change (ι (atPoint p P.adjoint x) : U) * atPoint p c u -
        atPoint p c u * ι (atPoint p P.adjoint x) =
        atPoint p c (ι x * u - u * ι x)
      simp only [← envelopingPointHom_apply, map_sub, map_mul, envelopingPointHom_ι]
    exact LinearMap.congr_fun he v

theorem envelopingPBWPair_finite [FiniteDimensional ℂ g] (n : ℕ) :
    FiniteDimensional ℂ (envelopingPBWPair P hP hA hder n).V :=
  envelopingPBWSubcomodule_finite P hP hA n

/-- The inclusion of the PBW coefficient into the ambient enveloping
algebra. -/
abbrev envelopingPBWEmbedding (n : ℕ) : (envelopingPBWPair P hP hA hder n).V →ₗ[ℂ] U :=
  (F n).subtype

@[simp] theorem envelopingPBWEmbedding_action (n : ℕ) (x : g)
    (v : (envelopingPBWPair P hP hA hder n).V) :
    envelopingPBWEmbedding P hP hA hder n ((envelopingPBWPair P hP hA hder n).action x v) =
      ι x * envelopingPBWEmbedding P hP hA hder n v -
        envelopingPBWEmbedding P hP hA hder n v * ι x := rfl

theorem envelopingPBWEmbedding_atPoint (n : ℕ) (p : A →ₐ[ℂ] ℂ)
    (v : (envelopingPBWPair P hP hA hder n).V) :
    envelopingPBWEmbedding P hP hA hder n
        (atPoint p (envelopingPBWPair P hP hA hder n).coaction v) =
      atPoint p c (envelopingPBWEmbedding P hP hA hder n v) := by
  letI := c
  have he : (envelopingPBWPair P hP hA hder n).coaction =
      (envelopingPBWSubcomodule P hP hA n).instComodule :=
    R.action_injective (action_coaction (envelopingPBWPair P hP hA hder n))
  rw [he]
  exact (atPoint_natural p _ (envelopingPBWSubcomodule P hP hA n).subtype.map_coact v).symm

end ClassicalFPP.Representations
