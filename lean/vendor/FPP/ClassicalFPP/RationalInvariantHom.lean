import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.CompactCoinvariants
import ClassicalFPP.RationalComoduleProduct

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B W U : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [AddCommGroup U] [Module ℂ U]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U) (hB : AlgebraicPointsSeparate B)

local notation "Wᵛ" => Module.Dual ℂ W
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "F" => dualTensorHomEquiv ℂ W U

/-- The rational tensor action on the dual of the source tensored with the target. -/
abbrev dualHomComodule : TauCeti.Comodule ℂ B (Wᵛ ⊗[ℂ] U) :=
  letI := finiteDual c hB
  letI := d
  tensor ℂ B Wᵛ U

local notation "t" => dualHomComodule c d hB

private theorem dualHom_atPoint (p : Points) (z : Wᵛ ⊗[ℂ] U) (w : W) :
    F (atPoint p.ofConv t z) w = atPoint p.ofConv d (F z (atPoint (p⁻¹).ofConv c w)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul φ u =>
    have h : atPoint p.ofConv t (φ ⊗ₜ[ℂ] u) =
        atPoint p.ofConv (finiteDual c hB) φ ⊗ₜ[ℂ] atPoint p.ofConv d u :=
      atPoint_tensor p.ofConv (finiteDual c hB) d φ u
    rw [h]
    change dualTensorHom ℂ W U _ w = atPoint p.ofConv d (dualTensorHom ℂ W U _ _)
    simp only [dualTensorHom_apply, finiteDual_atPoint, map_smul]

private theorem invariant_iff_colinear (z : Wᵛ ⊗[ℂ] U) :
    letI := t
    z ∈ CompactHecke.invariantVectors B (Wᵛ ⊗[ℂ] U) ↔
      ((F z).rTensor B).comp c.coact = d.coact.comp (F z) := by
  let _ := t
  rw [CompactHecke.mem_invariantVectors_iff]
  constructor
  · intro hz
    apply colinear_of_algebraicPoints hB (c := c) (d := d)
    intro p w
    let r : Points := toConv p
    have h := dualHom_atPoint c d hB r z (atPoint r.ofConv c w)
    have he : atPoint r.ofConv t z = z := by
      change LinearMap.tensorComponent r.ofConv.toLinearMap ((t).coact z) = z
      rw [hz, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
    rw [he, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne] at h
    exact h
  · intro hz
    apply tensor_eq_of_algebraicPoints hB
    intro p
    rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
    change atPoint p t z = z
    apply (F).injective
    apply LinearMap.ext
    intro w
    let r : Points := toConv p
    change F (atPoint r.ofConv t z) w = F z w
    rw [dualHom_atPoint, atPoint_natural r.ofConv (F z) hz, ← atPoint_convMul,
      mul_inv_cancel, atPoint_convOne]

/-- Invariants in the dual tensor product are the rationally equivariant linear maps. -/
def invariantTensorHomEquiv :
    letI := c
    letI := d
    letI := t
    CompactHecke.invariantVectors B (Wᵛ ⊗[ℂ] U) ≃ₗ[ℂ] Hom ℂ B W U := by
  letI := c
  letI := d
  letI := t
  let L : CompactHecke.invariantVectors B (Wᵛ ⊗[ℂ] U) →ₗ[ℂ] Hom ℂ B W U :=
    { toFun := fun z ↦ ⟨F z.val, (invariant_iff_colinear c d hB z.val).mp z.property⟩
      map_add' := fun x y ↦ Hom.ext fun _ ↦ LinearMap.congr_fun (map_add F x.val y.val) _
      map_smul' := fun r z ↦ Hom.ext fun _ ↦ LinearMap.congr_fun (map_smul F r z.val) _ }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext ((F).injective (congrArg Hom.toLinearMap h))
  · intro f
    refine ⟨⟨(F).symm f.toLinearMap, (invariant_iff_colinear c d hB _).mpr ?_⟩, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact f.map_coact
    · exact Hom.ext (fun x ↦ LinearMap.congr_fun ((F).apply_symm_apply f.toLinearMap) x)

/-- The rational conjugation coaction on Hom from a finite-dimensional comodule. -/
abbrev homComodule : TauCeti.Comodule ℂ B (W →ₗ[ℂ] U) :=
  transport (dualHomComodule c d hB) (dualTensorHomEquiv ℂ W U).symm

theorem homComodule_atPoint (p : Points) (f : W →ₗ[ℂ] U) (w : W) :
    atPoint p.ofConv (homComodule c d hB) f w =
      atPoint p.ofConv d (f (atPoint (p⁻¹).ofConv c w)) := by
  let E := dualTensorHomEquiv ℂ W U
  let _ := dualHomComodule c d hB
  let _ := homComodule c d hB
  have he := atPoint_natural p.ofConv E.symm.toLinearMap
    (transportHom (dualHomComodule c d hB) E.symm).map_coact f
  have h := congrArg (fun z ↦ E z w) he
  change E (atPoint p.ofConv (dualHomComodule c d hB) (E.symm f)) w =
    E (E.symm (atPoint p.ofConv (homComodule c d hB) f)) w at h
  rw [E.apply_symm_apply, dualHom_atPoint, E.apply_symm_apply] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Invariant Hom vectors are precisely colinear linear maps. -/
theorem homComodule_invariant_iff (f : W →ₗ[ℂ] U) :
    (homComodule c d hB).coact f = f ⊗ₜ[ℂ] (1 : B) ↔
      (f.rTensor B).comp c.coact = d.coact.comp f := by
  let E := dualTensorHomEquiv ℂ W U
  let _ := dualHomComodule c d hB
  let _ := homComodule c d hB
  have he := (transportHom (dualHomComodule c d hB) E.symm).map_coact_apply f
  change E.symm.toLinearMap.rTensor B ((homComodule c d hB).coact f) =
    (dualHomComodule c d hB).coact (E.symm f) at he
  have hi : (homComodule c d hB).coact f = f ⊗ₜ[ℂ] (1 : B) ↔
      E.symm f ∈ CompactHecke.invariantVectors B (Wᵛ ⊗[ℂ] U) := by
    rw [CompactHecke.mem_invariantVectors_iff]
    constructor
    · intro h
      rw [← he, h, LinearMap.rTensor_tmul]
      rfl
    · intro h
      apply (E.symm.rTensor B).injective
      change E.symm.toLinearMap.rTensor B ((homComodule c d hB).coact f) =
        E.symm.toLinearMap.rTensor B (f ⊗ₜ[ℂ] (1 : B))
      rw [he, h, LinearMap.rTensor_tmul]
      rfl
  rw [hi, invariant_iff_colinear, LinearEquiv.apply_symm_apply]

end ClassicalFPP.RationalComodule
