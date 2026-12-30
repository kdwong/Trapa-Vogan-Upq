import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Complex.Basic

noncomputable section

open Representation
open scoped TensorProduct

namespace ClassicalFPP

variable {G H U V : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private theorem tensor_projection_eq_self (ρ : Representation ℂ G U)
    (p : Module.End ℂ U) (hp : ∀ u ∈ ρ.invariants, p u = u)
    (t : U ⊗[ℂ] V) (ht : ∀ g, TensorProduct.map (ρ g) LinearMap.id t = t) :
    TensorProduct.map p (LinearMap.id : Module.End ℂ V) t = t := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let E := TensorProduct.equivFinsuppOfBasisRight (M := U) b
  have hn (f : Module.End ℂ U) (z : U ⊗[ℂ] V) (i) :
      E (TensorProduct.map f LinearMap.id z) i = f (E z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [E]
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
  apply E.injective
  apply Finsupp.ext
  intro i
  rw [hn]
  apply hp
  intro g
  exact (hn (ρ g) t i).symm.trans (congrArg (fun z => E z i) (ht g))

/-- Fixed vectors of an external tensor product are tensors of fixed vectors.
No finiteness hypothesis on the groups or their representations is required. -/
def externalTensorInvariantsEquiv (ρ : Representation ℂ G U) (σ : Representation ℂ H V) :
    ρ.invariants ⊗[ℂ] σ.invariants ≃ₗ[ℂ]
      (Representation.tprod (ρ.comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H))).invariants := by
  classical
  let R := Representation.tprod (ρ.comp (MonoidHom.fst G H))
    (σ.comp (MonoidHom.snd G H))
  let P := (exists_isCompl ρ.invariants).choose
  have hP := (exists_isCompl ρ.invariants).choose_spec
  let Q := (exists_isCompl σ.invariants).choose
  have hQ := (exists_isCompl σ.invariants).choose_spec
  let p := ρ.invariants.projectionOnto P hP
  let q := σ.invariants.projectionOnto Q hQ
  let J := TensorProduct.map ρ.invariants.subtype σ.invariants.subtype
  have hinv (z : ρ.invariants ⊗[ℂ] σ.invariants) : J z ∈ R.invariants := by
    intro g
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u v =>
      change TensorProduct.map (ρ g.1) (σ g.2) (u.val ⊗ₜ[ℂ] v.val) = _
      rw [TensorProduct.map_tmul, u.property, v.property]
      rfl
    | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw
  let e := J.codRestrict R.invariants hinv
  let d := (TensorProduct.map p q).comp R.invariants.subtype
  have hp : p.comp ρ.invariants.subtype = LinearMap.id :=
    Submodule.projectionOnto_comp_subtype hP
  have hq : q.comp σ.invariants.subtype = LinearMap.id :=
    Submodule.projectionOnto_comp_subtype hQ
  have hleft (x : R.invariants) :
      TensorProduct.map (ρ.invariants.subtype.comp p) (LinearMap.id : Module.End ℂ V) x.val = x.val := by
    apply tensor_projection_eq_self ρ _
      (fun u hu => congrArg Subtype.val (LinearMap.congr_fun hp ⟨u, hu⟩))
    intro g
    have hx := x.property (g, 1)
    change TensorProduct.map (ρ g) (σ 1) x.val = x.val at hx
    rw [map_one] at hx
    exact hx
  have hright (x : R.invariants) :
      TensorProduct.map (LinearMap.id : Module.End ℂ U) (σ.invariants.subtype.comp q) x.val = x.val := by
    have h := tensor_projection_eq_self σ (σ.invariants.subtype.comp q)
      (fun v hv => congrArg Subtype.val (LinearMap.congr_fun hq ⟨v, hv⟩))
      (TensorProduct.comm ℂ U V x.val) (fun h => by
        have hx : TensorProduct.map LinearMap.id (σ h) x.val = x.val := by
          have hx := x.property (1, h)
          change TensorProduct.map (ρ 1) (σ h) x.val = x.val at hx
          rw [map_one] at hx
          exact hx
        simpa only [TensorProduct.map_comm] using congrArg (TensorProduct.comm ℂ U V) hx)
    apply (TensorProduct.comm ℂ U V).injective
    simpa only [TensorProduct.map_comm] using h
  refine { e with invFun := d, left_inv := ?_, right_inv := ?_ }
  · intro z
    change TensorProduct.map p q (J z) = z
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hp, hq, TensorProduct.map_id]
    rfl
  · intro x
    apply Subtype.ext
    change J (TensorProduct.map p q x.val) = x.val
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have he : TensorProduct.map (ρ.invariants.subtype.comp p) (σ.invariants.subtype.comp q) =
        (TensorProduct.map (ρ.invariants.subtype.comp p) (LinearMap.id : Module.End ℂ V)).comp
          (TensorProduct.map (LinearMap.id : Module.End ℂ U) (σ.invariants.subtype.comp q)) := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [he, LinearMap.comp_apply, hright, hleft]

@[simp] theorem externalTensorInvariantsEquiv_tmul (ρ : Representation ℂ G U)
    (σ : Representation ℂ H V) (u : ρ.invariants) (v : σ.invariants) :
    (externalTensorInvariantsEquiv ρ σ (u ⊗ₜ[ℂ] v)).val = u.val ⊗ₜ[ℂ] v.val := rfl

end ClassicalFPP
