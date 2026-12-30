import ClassicalFPP.CompactSemisimple
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductUnitarity

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped MonoidAlgebra TensorProduct InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

universe u

variable {K B : Type u} [Group K] [CommRing B] [Algebra ℂ B]
  (ρ : Representation ℂ K B)

/-- A map from a finite-dimensional unitary representation to the
representation on the coordinate algebra. -/
structure FiniteUnitaryCoefficient where
  V : Type
  [add : AddCommGroup V]
  [module : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  representation : Representation ℂ K V
  form : InnerProductSpace.Core ℂ V
  invariant : ∀ k x y, form.inner (representation k x) (representation k y) = form.inner x y
  coefficient : representation.IntertwiningMap ρ

attribute [instance] FiniteUnitaryCoefficient.add FiniteUnitaryCoefficient.module FiniteUnitaryCoefficient.finite

namespace FiniteUnitaryCoefficient

/-- Multiplication of coefficient functions is induced by the tensor
product of their unitary representations. -/
def mul (hmul : ∀ k a b, ρ k (a * b) = ρ k a * ρ k b)
    (f g : FiniteUnitaryCoefficient ρ) : FiniteUnitaryCoefficient ρ := by
  let _ : NormedAddCommGroup f.V := f.form.toNormedAddCommGroup
  let _ : NormedAddCommGroup g.V := g.form.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ f.V := InnerProductSpace.ofCore f.form.toCore
  let _ : InnerProductSpace ℂ g.V := InnerProductSpace.ofCore g.form.toCore
  let F := (LinearMap.mul' ℂ B).comp (TensorProduct.map f.coefficient.toLinearMap g.coefficient.toLinearMap)
  refine ⟨f.V ⊗[ℂ] g.V, f.representation.tprod g.representation, InnerProductSpace.toCore, ?_, ⟨F, ?_⟩⟩
  · intro k x y
    let U := (f.representation k).isometryOfInner (f.invariant k)
    let V := (g.representation k).isometryOfInner (g.invariant k)
    change inner ℂ (TensorProduct.map U.toLinearMap V.toLinearMap x)
      (TensorProduct.map U.toLinearMap V.toLinearMap y) = inner ℂ x y
    exact TensorProduct.inner_map_map U V x y
  · intro k
    apply TensorProduct.ext'
    intro x y
    change F (f.representation k x ⊗ₜ[ℂ] g.representation k y) = ρ k (F (x ⊗ₜ[ℂ] y))
    simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      IntertwiningMap.toLinearMap_apply, f.coefficient.isIntertwining, g.coefficient.isIntertwining,
      hmul]

private theorem range_semisimple (f : FiniteUnitaryCoefficient ρ) :
    IsSemisimpleModule ℂ[K]
      (IntertwiningMap.equivLinearMapAsModule f.representation ρ f.coefficient).range := by
  let _ : NormedAddCommGroup f.V := f.form.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ f.V := InnerProductSpace.ofCore f.form.toCore
  let _ : IsSemisimpleRepresentation f.representation :=
    representation_semisimple_of_positive_invariant f.representation (innerₛₗ ℂ)
      ⟨fun x y ↦ inner_conj_symm y x⟩
      (fun x hx ↦ (re_inner_self_pos (𝕜 := ℂ)).mpr hx) f.invariant
  let _ : IsSemisimpleModule ℂ[K] f.representation.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp inferInstance
  exact IsSemisimpleModule.range _

/-- Addition of two coefficient functions is induced by the orthogonal
direct sum of their unitary representations. -/
def directSum (f g : FiniteUnitaryCoefficient ρ) : FiniteUnitaryCoefficient ρ := by
  let _ : NormedAddCommGroup f.V := f.form.toNormedAddCommGroup
  let _ : NormedAddCommGroup g.V := g.form.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ f.V := InnerProductSpace.ofCore f.form.toCore
  let _ : InnerProductSpace ℂ g.V := InnerProductSpace.ofCore g.form.toCore
  let t := (WithLp.linearEquiv 2 ℂ (f.V × g.V)).symm
  let ρ₀ : Representation ℂ K (f.V × g.V) :=
    { toFun := fun k ↦ (f.representation k).prodMap (g.representation k)
      map_one' := by ext <;> simp
      map_mul' := fun k l ↦ by
        apply LinearMap.ext
        intro x
        ext <;> simp [LinearMap.prodMap_apply, Module.End.mul_apply, map_mul] }
  let c := pullbackInnerProduct InnerProductSpace.toCore t.toLinearMap t.injective
  let φ := f.coefficient.toLinearMap.coprod g.coefficient.toLinearMap
  refine ⟨f.V × g.V, ρ₀, c, ?_, ⟨φ, ?_⟩⟩
  · intro k x y
    change inner ℂ (t (ρ₀ k x)) (t (ρ₀ k y)) = inner ℂ (t x) (t y)
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (f.invariant k x.1 y.1) (g.invariant k x.2 y.2)
  · intro k
    apply LinearMap.ext
    intro x
    change f.coefficient (f.representation k x.1) + g.coefficient (g.representation k x.2) =
      ρ k (f.coefficient x.1 + g.coefficient x.2)
    rw [map_add, f.coefficient.isIntertwining, g.coefficient.isIntertwining]

private def constant (hone : ∀ k, ρ k 1 = 1) : FiniteUnitaryCoefficient ρ :=
  ⟨ℂ, Representation.trivial ℂ K ℂ, InnerProductSpace.toCore, fun _ _ _ ↦ rfl,
    ⟨LinearMap.toSpanSingleton ℂ B 1, fun k ↦ LinearMap.ext fun a ↦ by
      change a • (1 : B) = ρ k (a • (1 : B))
      rw [map_smul, hone]⟩⟩

/-- Every element of the algebra generated by finite unitary
coefficients is a coefficient of one finite unitary representation. -/
theorem exists_coefficient_of_adjoin
    (hone : ∀ k, ρ k 1 = 1) (hmul : ∀ k a b, ρ k (a * b) = ρ k a * ρ k b)
    (entries : Set B) (hentries : Algebra.adjoin ℂ entries = ⊤)
    (hcoeff : ∀ a ∈ entries, ∃ f : FiniteUnitaryCoefficient ρ, ∃ v, f.coefficient v = a) :
    ∀ a : B, ∃ f : FiniteUnitaryCoefficient ρ, ∃ v, f.coefficient v = a := by
  let S : Subalgebra ℂ B :=
    { carrier := {a | ∃ f : FiniteUnitaryCoefficient ρ, ∃ v, f.coefficient v = a}
      mul_mem' := by
        rintro _ _ ⟨f, v, rfl⟩ ⟨g, w, rfl⟩
        exact ⟨mul ρ hmul f g, v ⊗ₜ[ℂ] w, rfl⟩
      one_mem' := ⟨constant ρ hone, (1 : ℂ), one_smul ℂ (1 : B)⟩
      add_mem' := by
        rintro _ _ ⟨f, v, rfl⟩ ⟨g, w, rfl⟩
        exact ⟨directSum ρ f g, (v, w), rfl⟩
      zero_mem' := ⟨constant ρ hone, (0 : ℂ), map_zero _⟩
      algebraMap_mem' := fun z ↦
        ⟨constant ρ hone, z, (Algebra.algebraMap_eq_smul_one z).symm⟩ }
  have h := Algebra.adjoin_le (S := S) hcoeff
  rw [hentries] at h
  exact fun a ↦ h (show a ∈ (⊤ : Subalgebra ℂ B) from by trivial)

/-- A representation spanned by the images of finite unitary
representations is semisimple. -/
theorem semisimple_of_unitary_coefficients
    (hc : ∀ a : B, ∃ f : FiniteUnitaryCoefficient ρ, ∃ v, f.coefficient v = a) :
    IsSemisimpleRepresentation ρ := by
  let P (f : FiniteUnitaryCoefficient ρ) : Submodule ℂ[K] ρ.asModule :=
    (IntertwiningMap.equivLinearMapAsModule f.representation ρ f.coefficient).range
  have htop : (⨆ f, P f) = ⊤ := by
    apply eq_top_iff.mpr
    intro a _
    obtain ⟨f, x, hx⟩ := hc a
    exact le_iSup P f ⟨x, hx⟩
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (isSemisimpleModule_of_isSemisimpleModule_submodule' (fun f ↦ range_semisimple ρ f) htop)

end FiniteUnitaryCoefficient

end ClassicalFPP
