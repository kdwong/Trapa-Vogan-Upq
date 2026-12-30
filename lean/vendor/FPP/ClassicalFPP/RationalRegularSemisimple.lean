import ClassicalFPP.RationalSemisimple
import ClassicalFPP.RationalCofree

noncomputable section

open WithConv TauCeti.Comodule Representation
open scoped MonoidAlgebra TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalComodule

universe u

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]

private theorem cofreeLift_counit_smul_apply {H : Type u} [AddCommGroup H] [Module ℂ H]
    (v : H) (a : B) :
    (cofreeLift (B := B) ((Coalgebra.counit (R := ℂ) (A := B)).smulRight v)) a =
      v ⊗ₜ[ℂ] a := by
  let ε := Coalgebra.counit (R := ℂ) (A := B)
  change (ε.smulRight v).rTensor B (Coalgebra.comul a) = _
  have h : (ε.smulRight v).rTensor B =
      (TensorProduct.mk ℂ H B v).comp ((TensorProduct.lid ℂ B).toLinearMap.comp (ε.rTensor B)) := by
    apply TensorProduct.ext'
    intro x y
    simp [ε, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
  rw [h]
  simp [ε, Coalgebra.rTensor_counit_comul]

/-- If the regular comodule is semisimple, then so is every rational
comodule. The natural embedding into a sum of regular comodules is given
by the original coaction. -/
theorem pointRepresentation_semisimple_of_regular
    (hB : AlgebraicPointsSeparate B)
    (hreg : IsSemisimpleRepresentation (pointRepresentation (inferInstance : TauCeti.Comodule ℂ B B)))
    {V : Type u} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V) :
    IsSemisimpleRepresentation (pointRepresentation c) := by
  let _ := c
  let d := cofree (B := B) (H := V)
  let ρ := pointRepresentation d
  let reg := pointRepresentation (inferInstance : TauCeti.Comodule ℂ B B)
  let R := ℂ[WithConv (B →ₐ[ℂ] ℂ)]
  let f (v : V) : reg.IntertwiningMap ρ := pointHomEquiv hB _ d
    (cofreeLift (B := B) ((Coalgebra.counit (R := ℂ) (A := B)).smulRight v))
  let F (v : V) := IntertwiningMap.equivLinearMapAsModule reg ρ (f v)
  let S (v : V) : Submodule R ρ.asModule := (F v).range
  let _ : IsSemisimpleModule R reg.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule reg).mp hreg
  have hs (v : V) : IsSemisimpleModule R (S v) := IsSemisimpleModule.range (F v)
  have hspan : (⨆ v, S v) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    change ρ.asModuleEquiv.symm x ∈ (⨆ v, S v)
    induction (ρ.asModuleEquiv.symm x) using TensorProduct.induction_on with
    | zero => exact (⨆ v, S v).zero_mem
    | add a b ha hb => exact (⨆ v, S v).add_mem ha hb
    | tmul v a =>
      apply le_iSup S v
      exact ⟨a, cofreeLift_counit_smul_apply v a⟩
  let _ : IsSemisimpleModule R ρ.asModule := isSemisimpleModule_of_isSemisimpleModule_submodule' hs hspan
  let j := cofreeLift (B := B) (LinearMap.id : V →ₗ[ℂ] V)
  let j₀ := pointHomEquiv hB c d j
  apply (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
  refine IsSemisimpleModule.of_injective (IntertwiningMap.equivLinearMapAsModule _ _ j₀) ?_
  intro v w h
  change j v = j w at h
  let v₀ : V := v
  let w₀ : V := w
  exact (cofreeLift_counit (B := B) (LinearMap.id : V →ₗ[ℂ] V) v₀).symm.trans
    ((congrArg (cofreeCounit (B := B) (H := V)) h).trans (cofreeLift_counit (B := B) (LinearMap.id : V →ₗ[ℂ] V) w₀))

/-- Linear reductivity follows algebraically from semisimplicity of the
regular coordinate comodule. -/
theorem isLinearlyReductive_of_regular_semisimple
    (hB : AlgebraicPointsSeparate B)
    (hreg : IsSemisimpleRepresentation (pointRepresentation (inferInstance : TauCeti.Comodule ℂ B B))) :
    IsLinearlyReductive.{u} B := by
  intro V W _ _ _ _ c d _ q hq
  let ρ := pointRepresentation c
  let η := pointRepresentation d
  let Q := IntertwiningMap.equivLinearMapAsModule ρ η (pointHomEquiv hB c d q)
  let _ : IsSemisimpleModule ℂ[WithConv (B →ₐ[ℂ] ℂ)] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (pointRepresentation_semisimple_of_regular hB hreg c)
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property Q hq LinearMap.id
  let s₀ := (pointHomEquiv hB d c).symm ((IntertwiningMap.equivLinearMapAsModule η ρ).symm s)
  exact ⟨s₀, fun w ↦ LinearMap.congr_fun hs w⟩

end ClassicalFPP.RationalComodule

#print axioms ClassicalFPP.RationalComodule.isLinearlyReductive_of_regular_semisimple

