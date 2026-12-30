import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

namespace ClassicalFPP

variable {F U V : Type*} [Field F]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup V] [Module F V]

/-- Two endomorphisms preserving a perfect pairing have reciprocal determinants. -/
theorem det_mul_det_eq_one_of_perfectPairing
    (b : V ≃ₗ[F] Module.Dual F U) (a : U ≃ₗ[F] U) (d : Module.End F V)
    (h : ∀ v u, b (d v) (a u) = b v u) :
    a.toLinearMap.det * d.det = 1 := by
  have hadj : b.toLinearMap.comp (d.comp b.symm.toLinearMap) =
      a.symm.toLinearMap.dualMap := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro u
    change b (d (b.symm f)) u = f (a.symm u)
    have he := h (b.symm f) (a.symm u)
    rwa [a.apply_symm_apply, b.apply_symm_apply] at he
  have hd : d.det = a.symm.toLinearMap.det := by
    rw [← LinearMap.det_conj d b, hadj, LinearMap.det_dualMap]
  have hcomp : a.toLinearMap.comp a.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext a.apply_symm_apply
  rw [hd, ← LinearMap.det_comp, hcomp, LinearMap.det_id]

section Quotient

variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- If an automorphism preserves a decomposition into three subspaces and
preserves a perfect pairing of the last two, it acts with determinant one on
the quotient by the first subspace. -/
theorem det_quotient_eq_one_of_perfectPairing
    (L U V : Submodule F E) (hUV : Disjoint U V) (hL : IsCompl L (U ⊔ V))
    (b : V ≃ₗ[F] Module.Dual F U) (a : E ≃ₗ[F] E)
    (hL' : L ≤ L.comap a.toLinearMap) (hU : U ≤ U.comap a.toLinearMap)
    (hV : V ≤ V.comap a.toLinearMap)
    (h : ∀ v u, b (a.toLinearMap.restrict hV v) (a.toLinearMap.restrict hU u) = b v u) :
    (L.mapQ L a.toLinearMap hL').det = 1 := by
  let s : U × V →ₗ[F] E := U.subtype.coprod V.subtype
  have hs : s.range = U ⊔ V := by
    dsimp only [s]
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  have hi : Function.Injective s := LinearMap.ker_eq_bot.mp (by
    have hdis : Disjoint (LinearMap.range U.subtype) (LinearMap.range V.subtype) := by
      rw [Submodule.range_subtype, Submodule.range_subtype]
      exact hUV
    dsimp only [s]
    rw [LinearMap.ker_coprod_of_disjoint_range _ _ hdis, Submodule.ker_subtype,
      Submodule.ker_subtype, Submodule.prod_bot])
  let e := ((LinearEquiv.ofInjective s hi).trans (LinearEquiv.ofEq _ _ hs)).trans
    (L.quotientEquivOfIsCompl (U ⊔ V) hL).symm
  let aU := a.toLinearMap.restrict hU
  let aV := a.toLinearMap.restrict hV
  let aL := L.mapQ L a.toLinearMap hL'
  have hq (x : U × V) : e x = L.mkQ ((x.1 : E) + (x.2 : E)) := rfl
  have he : aL.comp e.toLinearMap = e.toLinearMap.comp (LinearMap.prodMap aU aV) := by
    apply LinearMap.ext
    intro x
    change aL (e x) = e (aU x.1, aV x.2)
    rw [hq, hq]
    change L.mkQ (a ((x.1 : E) + (x.2 : E))) = L.mkQ (a (x.1 : E) + a (x.2 : E))
    rw [map_add]
  have hc : aL = e.toLinearMap.comp ((LinearMap.prodMap aU aV).comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro y
    have h' := LinearMap.congr_fun he (e.symm y)
    change aL (e (e.symm y)) = e ((LinearMap.prodMap aU aV) (e.symm y)) at h'
    rwa [e.apply_symm_apply] at h'
  have hUinj : Function.Injective aU := by
    intro x y hxy
    exact Subtype.ext (a.injective (congrArg Subtype.val hxy))
  let aU' := LinearEquiv.ofInjectiveEndo aU hUinj
  calc
    aL.det = (LinearMap.prodMap aU aV).det := by
      rw [hc, LinearMap.det_conj]
    _ = aU.det * aV.det := LinearMap.det_prodMap aU aV
    _ = 1 := det_mul_det_eq_one_of_perfectPairing b aU' aV h

end Quotient

end ClassicalFPP

