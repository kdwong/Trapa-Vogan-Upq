import SharedGK.Modules.Basic
import ClassicalFPP.ExternalTensorInvariants
import ClassicalFPP.FirstLevel
import ClassicalFPP.RetainedCoinducedProduct
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactCoinductionExactness
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

noncomputable section

open Representation
open scoped TensorProduct

namespace ClassicalFPP

private def invariantsCongr {K Y Z : Type*} [Group K]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {ρ : Representation ℂ K Y} {σ : Representation ℂ K Z} (e : ρ.Equiv σ) :
    ρ.invariants ≃ₗ[ℂ] σ.invariants where
  toFun x := ⟨e x.val, fun k =>
    (e.toIntertwiningMap.isIntertwining ρ σ k x.val).symm.trans
      (congrArg e (x.property k))⟩
  invFun x := ⟨e.symm x.val, fun k =>
    (e.symm.toIntertwiningMap.isIntertwining σ ρ k x.val).symm.trans
      (congrArg e.symm (x.property k))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)

variable {G H U W V X : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  (τ : Representation ℂ G U) (σ : Representation ℂ H W)
  (ρ : Representation ℂ G V) (π : Representation ℂ H X)

set_option quotPrecheck false in
local notation "ext[" a "," b "]" => Representation.tprod
  ((a).comp (MonoidHom.fst G H)) ((b).comp (MonoidHom.snd G H))

private def externalTensorLinearHomEquiv :
    ext[(linHom τ ρ),(linHom σ π)].Equiv (linHom ext[τ,σ] ext[ρ,π]) := by
  refine Representation.Equiv.mk (homTensorHomEquiv ℂ U W V X) ?_
  intro gh
  apply TensorProduct.ext'
  intro f g
  apply TensorProduct.ext'
  intro u w
  simp [Representation.linHom, Representation.tprod_apply,
    homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]

/-- Compact multiplicity spaces factor under external tensor products.
Only the two compact-type spaces are assumed finite-dimensional. -/
def externalTensorIntertwiningEquiv :
    IntertwiningMap τ ρ ⊗[ℂ] IntertwiningMap σ π ≃ₗ[ℂ]
      IntertwiningMap ext[τ,σ] ext[ρ,π] :=
  (TensorProduct.congr (invariantsEquivIntertwiningMap τ ρ).symm
    (invariantsEquivIntertwiningMap σ π).symm).trans
    ((externalTensorInvariantsEquiv (linHom τ ρ) (linHom σ π)).trans
      ((invariantsCongr (externalTensorLinearHomEquiv τ σ ρ π)).trans
        (invariantsEquivIntertwiningMap ext[τ,σ] ext[ρ,π])))

@[simp] theorem externalTensorIntertwiningEquiv_tmul
    (f : IntertwiningMap τ ρ) (g : IntertwiningMap σ π) (u : U) (w : W) :
    externalTensorIntertwiningEquiv τ σ ρ π (f ⊗ₜ[ℂ] g) (u ⊗ₜ[ℂ] w) =
      f u ⊗ₜ[ℂ] g w := by
  change homTensorHomEquiv ℂ U W V X
    (f.toLinearMap ⊗ₜ[ℂ] g.toLinearMap) (u ⊗ₜ[ℂ] w) = _
  simp

/-- The multiplicity formula in the product argument of Corollary 10.2. -/
theorem finrank_externalTensor_intertwining
    [FiniteDimensional ℂ (IntertwiningMap τ ρ)]
    [FiniteDimensional ℂ (IntertwiningMap σ π)] :
    Module.finrank ℂ (IntertwiningMap ext[τ,σ] ext[ρ,π]) =
      Module.finrank ℂ (IntertwiningMap τ ρ) * Module.finrank ℂ (IntertwiningMap σ π) := by
  rw [← (externalTensorIntertwiningEquiv τ σ ρ π).finrank_eq, Module.finrank_tensorProduct]

/-- A compact type occurs in an external product exactly when both factors occur. -/
theorem occurs_externalTensor_iff :
    Occurs ext[τ,σ] ext[ρ,π] ↔ Occurs τ ρ ∧ Occurs σ π := by
  let E := externalTensorIntertwiningEquiv τ σ ρ π
  constructor
  · rintro ⟨f, hf⟩
    have ht : E.symm f ≠ 0 := by
      intro hz
      exact hf (E.symm.injective (hz.trans E.symm.map_zero.symm))
    have h₁ : Nontrivial (IntertwiningMap τ ρ) := by
      by_contra hn
      let : Subsingleton (IntertwiningMap τ ρ) := not_nontrivial_iff_subsingleton.mp hn
      exact ht (Subsingleton.elim _ _)
    have h₂ : Nontrivial (IntertwiningMap σ π) := by
      by_contra hn
      let : Subsingleton (IntertwiningMap σ π) := not_nontrivial_iff_subsingleton.mp hn
      exact ht (Subsingleton.elim _ _)
    exact ⟨exists_ne 0, exists_ne 0⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    let : Nontrivial (IntertwiningMap τ ρ) := ⟨⟨f, 0, hf⟩⟩
    let : Nontrivial (IntertwiningMap σ π) := ⟨⟨g, 0, hg⟩⟩
    obtain ⟨t, ht⟩ := exists_ne (0 : IntertwiningMap τ ρ ⊗[ℂ] IntertwiningMap σ π)
    exact ⟨E t, fun hz => ht (E.injective (hz.trans E.map_zero.symm))⟩

section CoinducedProducts

open Langlands.RealCoveringGroups

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section ProductMultiplicity

variable {K L C B U W V X : Type*} [Group K] [Group L] [Group C] [Group B]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  (μ : Representation ℂ K U) (ν : Representation ℂ L W)
  (ρ : Representation ℂ C V) (σ : Representation ℂ B X)
  (i : C →* K) (j : B →* L)

local notation "Ext[" a "," b ";" G "," H "]" =>
  Representation.tprod ((a).comp (MonoidHom.fst G H)) ((b).comp (MonoidHom.snd G H))

/-- Compact Frobenius reciprocity on a product identifies the full
multiplicity with the tensor product of the two compact multiplicities. -/
def coinducedProductMultiplicityEquiv :
    (μ.IntertwiningMap (coind i ρ)) ⊗[ℂ] (ν.IntertwiningMap (coind j σ)) ≃ₗ[ℂ]
      IntertwiningMap Ext[μ,ν;K,L] (coind (i.prodMap j) Ext[ρ,σ;C,B]) :=
  (TensorProduct.congr (coinducedIntertwiningEquiv i μ ρ) (coinducedIntertwiningEquiv j ν σ)).trans
    ((externalTensorIntertwiningEquiv (μ.comp i) (ν.comp j) ρ σ).trans
      (coinducedIntertwiningEquiv (i.prodMap j) Ext[μ,ν;K,L] Ext[ρ,σ;C,B]).symm)

/-- The product multiplicity equivalence is induced by the pointwise
tensor of the equivariant functions. -/
theorem coinducedProductMultiplicityEquiv_tmul
    (f : μ.IntertwiningMap (coind i ρ)) (g : ν.IntertwiningMap (coind j σ)) :
    coinducedProductMultiplicityEquiv μ ν ρ σ i j (f ⊗ₜ[ℂ] g) =
      (coinducedProductIntertwiner i j ρ σ).comp
        (externalTensorIntertwiningEquiv μ ν (coind i ρ) (coind j σ) (f ⊗ₜ[ℂ] g)) := by
  let E := coinducedIntertwiningEquiv (i.prodMap j) Ext[μ,ν;K,L] Ext[ρ,σ;C,B]
  apply E.injective
  have h :
      E (coinducedProductMultiplicityEquiv μ ν ρ σ i j (f ⊗ₜ[ℂ] g)) =
        externalTensorIntertwiningEquiv (μ.comp i) (ν.comp j) ρ σ
          (coinducedIntertwiningEquiv i μ ρ f ⊗ₜ[ℂ] coinducedIntertwiningEquiv j ν σ g) := by
    simp only [coinducedProductMultiplicityEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      E]
    exact E.apply_symm_apply _
  rw [h]
  apply IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro u v
  change externalTensorIntertwiningEquiv (μ.comp i) (ν.comp j) ρ σ
      (coinducedIntertwiningEquiv i μ ρ f ⊗ₜ[ℂ] coinducedIntertwiningEquiv j ν σ g) (u ⊗ₜ[ℂ] v) =
    ((coinducedProductIntertwiner i j ρ σ)
      (externalTensorIntertwiningEquiv μ ν (coind i ρ) (coind j σ) (f ⊗ₜ[ℂ] g) (u ⊗ₜ[ℂ] v))).val 1
  rw [externalTensorIntertwiningEquiv_tmul, externalTensorIntertwiningEquiv_tmul,
    coinducedProductIntertwiner_tmul]
  rfl

end ProductMultiplicity

section Spectator

variable {K L U W V X : Type*} [Group K] [Group L]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  (μ : Representation ℂ K U) (ν : Representation ℂ L W)
  (ρ : Representation ℂ K V) (σ : Representation ℂ L X)

local notation "Ext[" a "," b "]" =>
  Representation.tprod ((a).comp (MonoidHom.fst K L)) ((b).comp (MonoidHom.snd K L))

/-- A scalar action on a local compact multiplicity has the same scalar
on the product multiplicity when the operator acts identically on the
spectator factor. -/
theorem externalTensorMultiplicity_left_scalar
    (A : ρ.IntertwiningMap ρ) (s : ℂ)
    (hA : IntertwiningMap.llcomp μ ρ ρ A = s • LinearMap.id) :
    let a : IntertwiningMap (ρ.comp (MonoidHom.fst K L)) (ρ.comp (MonoidHom.fst K L)) :=
      ⟨A.toLinearMap, fun gh ↦ A.isIntertwining' gh.1⟩
    IntertwiningMap.llcomp Ext[μ,ν] Ext[ρ,σ] Ext[ρ,σ]
      (a.tensor (IntertwiningMap.id (σ.comp (MonoidHom.snd K L)))) = s • LinearMap.id := by
  intro a
  apply LinearMap.ext
  intro f
  let E := externalTensorIntertwiningEquiv μ ν ρ σ
  obtain ⟨w, rfl⟩ := E.surjective f
  let P := IntertwiningMap.llcomp Ext[μ,ν] Ext[ρ,σ] Ext[ρ,σ]
    (a.tensor (IntertwiningMap.id (σ.comp (MonoidHom.snd K L))))
  change P (E w) = s • E w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
  | tmul x y =>
    apply IntertwiningMap.toLinearMap_injective
    apply TensorProduct.ext'
    intro u v
    have h := LinearMap.congr_fun hA x
    change A.comp x = s • x at h
    have hu := congrArg (fun t : μ.IntertwiningMap ρ ↦ t u) h
    change A (x u) = s • x u at hu
    change (a.tensor (IntertwiningMap.id (σ.comp (MonoidHom.snd K L))))
        (E (x ⊗ₜ[ℂ] y) (u ⊗ₜ[ℂ] v)) = s • E (x ⊗ₜ[ℂ] y) (u ⊗ₜ[ℂ] v)
    simp only [E, externalTensorIntertwiningEquiv_tmul, IntertwiningMap.tensor_apply,
      IntertwiningMap.id_apply]
    change A (x u) ⊗ₜ[ℂ] y v = s • (x u ⊗ₜ[ℂ] y v)
    rw [hu, TensorProduct.smul_tmul']

end Spectator

end CoinducedProducts

end ClassicalFPP
