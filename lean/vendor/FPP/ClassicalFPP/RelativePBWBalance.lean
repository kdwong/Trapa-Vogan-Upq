import ClassicalFPP.RelativePBWCoordinates
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section

namespace ClassicalFPP

open scoped TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I J V : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J]
  [AddCommGroup V] [Module ℂ V] (H : LieSubalgebra ℂ g) {P : Submodule ℂ g}
  (hP : IsCompl P H.toSubmodule) (b : Module.Basis I ℂ P) (e : Module.Basis J ℂ H)
  (ρ : H →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "jH" => (UniversalEnvelopingAlgebra.ι ℂ : H →ₗ⁅ℂ⁆ U H)
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ H.incl

private abbrev envelopingRepresentation : U H →ₐ[ℂ] Module.End ℂ V :=
  UniversalEnvelopingAlgebra.lift ℂ ρ

local notation "A" => envelopingRepresentation H ρ

private theorem envelopingRepresentation_generator (x : H) : A (jH x) = ρ x :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ ρ x

/-- The balancing relations imposed by the smaller Lie algebra. -/
def envelopingBalancing (x : H) : Module.End ℂ (V ⊗[ℂ] U g) :=
  (ρ x).rTensor (U g) - (LinearMap.mulRight ℂ (inc (jH x))).lTensor V

@[simp] theorem envelopingBalancing_tmul (x : H) (v : V) (u : U g) :
    envelopingBalancing H ρ x (v ⊗ₜ[ℂ] u) =
      ρ x v ⊗ₜ[ℂ] u - v ⊗ₜ[ℂ] (u * inc (jH x)) := rfl

local instance : AddCommGroup (V ⊗[ℂ] U g) := TensorProduct.addCommGroup

/-- The span of the diagonal Lie algebra relations. -/
def envelopingBalanceRelations : Submodule ℂ (V ⊗[ℂ] U g) :=
  ⨆ x : H, LinearMap.range (envelopingBalancing H ρ x)

local notation "Rel" => envelopingBalanceRelations H ρ
private abbrev balanceProj := (Rel).mkQ
local notation "q" => balanceProj H ρ

/-- A Lie algebra balancing relation implies balancing over its enveloping algebra. -/
theorem envelopingBalance_mkQ (v : V) (u : U g) (c : U H) :
    q (v ⊗ₜ[ℂ] (u * inc c)) = q (A c v ⊗ₜ[ℂ] u) := by
  induction c using TauCeti.UniversalEnvelopingAlgebra.induction_ι ℂ H generalizing u v with
  | ι x =>
    have hr : envelopingBalancing H ρ x (v ⊗ₜ[ℂ] u) ∈ Rel :=
      le_iSup (fun x ↦ LinearMap.range (envelopingBalancing H ρ x)) x
        (LinearMap.mem_range_self _ _)
    have hz := (Submodule.Quotient.mk_eq_zero Rel).mpr hr
    change q (envelopingBalancing H ρ x (v ⊗ₜ[ℂ] u)) = 0 at hz
    rw [envelopingBalancing_tmul, map_sub, sub_eq_zero] at hz
    rw [envelopingRepresentation_generator]
    exact hz.symm
  | algebraMap r =>
    have hi : inc (algebraMap ℂ (U H) r) = algebraMap ℂ (U g) r :=
      AlgHom.commutes inc r
    have hA : A (algebraMap ℂ (U H) r) = r • (LinearMap.id : Module.End ℂ V) :=
      (AlgHom.commutes A r).trans (Algebra.algebraMap_eq_smul_one _)
    rw [hi, hA, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
      LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add c d hc hd =>
    rw [map_add inc, mul_add, TensorProduct.tmul_add, map_add q, map_add A,
      LinearMap.add_apply, TensorProduct.add_tmul, map_add q, hc, hd]
  | mul c d hc hd =>
    rw [map_mul inc, ← mul_assoc, hd, hc, map_mul A, Module.End.mul_apply]

/-- Apply each smaller enveloping coefficient to the vector in the first tensor factor. -/
def relativePBWReduction : V ⊗[ℂ] U g →ₗ[ℂ] ((I →₀ ℕ) →₀ V) :=
  let t := TensorProduct.finsuppRight (R := ℂ) (S := ℂ) (M := V) (N := U H) (ι := I →₀ ℕ)
  let f : V ⊗[ℂ] U H →ₗ[ℂ] V := TensorProduct.lift (A).toLinearMap.flip
  (Finsupp.mapRange.linearMap f).comp
    (t.toLinearMap.comp (LinearMap.lTensor V (relativePBWCoordinates H hP b e).toLinearMap))

@[simp] theorem relativePBWReduction_tmul (v : V) (u : U g) (a : I →₀ ℕ) :
    relativePBWReduction H hP b e ρ (v ⊗ₜ[ℂ] u) a = A (relativePBWCoordinates H hP b e u a) v := by
  simp only [relativePBWReduction, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, TensorProduct.finsuppRight_apply_tmul_apply,
    TensorProduct.lift.tmul, LinearMap.flip_apply, AlgHom.toLinearMap_apply]

private theorem relativePBWReduction_ker : Rel ≤ LinearMap.ker (relativePBWReduction H hP b e ρ) := by
  rw [envelopingBalanceRelations, iSup_le_iff]
  intro x
  rw [LinearMap.range_le_ker_iff]
  apply TensorProduct.ext'
  intro v u
  ext a
  simp only [LinearMap.comp_apply, envelopingBalancing_tmul, map_sub, Finsupp.sub_apply,
    relativePBWReduction_tmul, relativePBWCoordinates_right_mul, Finsupp.mapRange_apply,
    map_mul A, Module.End.mul_apply, envelopingRepresentation_generator, sub_self,
    LinearMap.zero_apply, Finsupp.zero_apply]

private def relativePBWReducedMap : ((V ⊗[ℂ] U g) ⧸ Rel) →ₗ[ℂ] ((I →₀ ℕ) →₀ V) :=
  (Rel).liftQ (relativePBWReduction H hP b e ρ) (relativePBWReduction_ker H hP b e ρ)

private def relativePBWReducedInverse : ((I →₀ ℕ) →₀ V) →ₗ[ℂ] ((V ⊗[ℂ] U g) ⧸ Rel) :=
  Finsupp.lsum ℂ fun a ↦ (q).comp ((TensorProduct.mk ℂ V (U g)).flip (complementPBWMonomial b a))

private theorem relativePBWReducedInverse_single (a : I →₀ ℕ) (v : V) :
    relativePBWReducedInverse H b ρ (Finsupp.single a v) =
      q (v ⊗ₜ[ℂ] complementPBWMonomial b a) :=
  Finsupp.lsum_single ℂ _ _ _

private theorem relativePBWReduction_factor (a : I →₀ ℕ) (v : V) (c : U H) :
    relativePBWReduction H hP b e ρ (v ⊗ₜ[ℂ] (complementPBWMonomial b a * inc c)) =
      Finsupp.single a (A c v) := by
  classical
  ext i
  by_cases h : i = a
  · subst i
    simp only [relativePBWReduction_tmul, relativePBWCoordinates_factor, Finsupp.single_eq_same]
  · simp only [relativePBWReduction_tmul, relativePBWCoordinates_factor, Finsupp.single_eq_of_ne h,
      map_zero, LinearMap.zero_apply]

@[simp] theorem relativePBWReduction_monomial (a : I →₀ ℕ) (v : V) :
    relativePBWReduction H hP b e ρ (v ⊗ₜ[ℂ] complementPBWMonomial b a) = Finsupp.single a v := by
  have he := relativePBWReduction_factor H hP b e ρ a v 1
  rw [map_one inc, mul_one, map_one A, Module.End.one_apply] at he
  exact he

/-- The relative enveloping quotient consists of complement monomials with a vector in each coefficient. -/
def relativePBWBalanceEquiv : ((V ⊗[ℂ] U g) ⧸ Rel) ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V) := by
  let F := relativePBWReduction H hP b e ρ
  let M := relativePBWReducedMap H hP b e ρ
  let N := relativePBWReducedInverse H b ρ
  have hl : N.comp F = q := by
    apply TensorProduct.ext'
    intro v u
    have he : (N.comp F).comp (TensorProduct.mk ℂ V (U g) v) =
        (q).comp (TensorProduct.mk ℂ V (U g) v) := by
      apply (H.relativePBWBasis hP b e).ext
      rintro ⟨a, c⟩
      rw [H.relativePBWBasis_apply hP b e]
      change N (F (v ⊗ₜ[ℂ] (complementPBWMonomial b a * inc (e.pbwBasis c)))) =
        q (v ⊗ₜ[ℂ] (complementPBWMonomial b a * inc (e.pbwBasis c)))
      rw [show F _ = _ from relativePBWReduction_factor H hP b e ρ a v (e.pbwBasis c)]
      exact (relativePBWReducedInverse_single H b ρ _ _).trans (envelopingBalance_mkQ H ρ _ _ _).symm
    exact LinearMap.congr_fun he u
  have hr : M.comp N = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a v
    change M (N (Finsupp.single a v)) = Finsupp.single a v
    rw [show N _ = _ from relativePBWReducedInverse_single H b ρ a v]
    change F (v ⊗ₜ[ℂ] complementPBWMonomial b a) = Finsupp.single a v
    exact relativePBWReduction_monomial H hP b e ρ a v
  exact { M with
    invFun := N
    left_inv := fun x ↦ by
      obtain ⟨z, rfl⟩ := (Rel).mkQ_surjective x
      exact LinearMap.congr_fun hl z
    right_inv := LinearMap.congr_fun hr }

@[simp] theorem relativePBWBalanceEquiv_mkQ (z : V ⊗[ℂ] U g) :
    relativePBWBalanceEquiv H hP b e ρ (q z) = relativePBWReduction H hP b e ρ z := rfl

end ClassicalFPP
