import SharedGK.Modules.Basic
import ClassicalFPP.RationalFiniteDual

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule WithConv

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]

local notation "Vdual" => Module.Dual ℂ V
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "Cofree" => cofree (B := B) (H := Vdual)
local notation "ε" => cofreeCounit (B := B) (H := Vdual)
private abbrev valueAt (p : Points) : (Vdual ⊗[ℂ] B) →ₗ[ℂ] Vdual :=
  LinearMap.tensorComponent p.ofConv.toLinearMap

private theorem valueAt_cofree (p : Points) (t : Vdual ⊗[ℂ] B) :
    ε (atPoint p.ofConv Cofree t) = valueAt p t := by
  have h := LinearMap.tensorComponent_map p.ofConv.toLinearMap ε
    (LinearMap.id : B →ₗ[ℂ] B) ((Cofree).coact t)
  rw [LinearMap.comp_id] at h
  change valueAt p ((ε).rTensor B ((Cofree).coact t)) = ε (atPoint p.ofConv Cofree t) at h
  rw [cofreeCounit_coact] at h
  exact h.symm

private theorem valueAt_translate (p q : Points) (t : Vdual ⊗[ℂ] B) :
    valueAt q (atPoint p.ofConv Cofree t) = valueAt (q * p) t := by
  rw [← valueAt_cofree, ← atPoint_convMul, valueAt_cofree]

variable (c : TauCeti.Comodule ℂ B V)

/-- Coefficients of the contragredient orbit of a linear functional, in the cofree comodule. -/
def restrictedDualSubspace : Submodule ℂ (Vdual ⊗[ℂ] B) where
  carrier := {t | ∀ (p : Points) v, valueAt p t v = ε t (atPoint (p⁻¹).ofConv c v)}
  zero_mem' := by simp
  add_mem' := by
    intro t s ht hs p v
    change ∀ (p : Points) v, valueAt p t v = ε t (atPoint (p⁻¹).ofConv c v) at ht
    change ∀ (p : Points) v, valueAt p s v = ε s (atPoint (p⁻¹).ofConv c v) at hs
    simp only [map_add, LinearMap.add_apply, ht p v, hs p v]
  smul_mem' := by
    intro a t ht p v
    change ∀ (p : Points) v, valueAt p t v = ε t (atPoint (p⁻¹).ofConv c v) at ht
    simp only [map_smul, LinearMap.smul_apply, ht p v]

theorem mem_restrictedDualSubspace (t : Vdual ⊗[ℂ] B) :
    t ∈ restrictedDualSubspace c ↔
      ∀ (p : Points) v, valueAt p t v = ε t (atPoint (p⁻¹).ofConv c v) := Iff.rfl

/-- The rational contragredient is the subcomodule of cofree tensors whose
evaluations are the orbit of their counit under the dual action. -/
def restrictedDualSubcomodule (hB : AlgebraicPointsSeparate B) :
    letI := Cofree
    TauCeti.Subcomodule ℂ B (Vdual ⊗[ℂ] B) :=
  subcomoduleOfAlgebraicPoints hB Cofree (restrictedDualSubspace c) (by
    intro p t ht
    apply (mem_restrictedDualSubspace c _).mpr
    intro q v
    let p' : Points := toConv p
    change valueAt q (atPoint p'.ofConv Cofree t) v =
      ε (atPoint p'.ofConv Cofree t) (atPoint (q⁻¹).ofConv c v)
    have e := (mem_restrictedDualSubspace c _).mp ht
    rw [valueAt_translate, valueAt_cofree, e, e, mul_inv_rev, atPoint_convMul])

variable (hB : AlgebraicPointsSeparate B)

local instance restrictedDualCofree : TauCeti.Comodule ℂ B (Vdual ⊗[ℂ] B) := Cofree

/-- The vector space of rational functionals in the algebraic dual. -/
abbrev RestrictedDual := ↥(restrictedDualSubcomodule c hB)

local notation "Rdual" => RestrictedDual c hB

/-- The dual coaction restricted to the rational functionals. -/
abbrev restrictedDualCoaction : TauCeti.Comodule ℂ B Rdual := inferInstance

/-- Evaluation at the identity embeds the restricted dual in the algebraic dual. -/
def restrictedDualEvaluation : Rdual →ₗ[ℂ] Vdual :=
  (ε).comp (restrictedDualSubcomodule c hB).toSubmodule.subtype

local notation "ev" => restrictedDualEvaluation c hB

theorem restrictedDualEvaluation_injective : Function.Injective ev := by
  intro t s h
  apply Subtype.ext
  apply tensor_eq_of_algebraicPoints hB
  intro p
  apply LinearMap.ext
  intro v
  let q : Points := toConv p
  change valueAt q (t : Vdual ⊗[ℂ] B) v = valueAt q (s : Vdual ⊗[ℂ] B) v
  rw [(mem_restrictedDualSubspace c _).mp t.property,
    (mem_restrictedDualSubspace c _).mp s.property]
  exact LinearMap.congr_fun h (atPoint (q⁻¹).ofConv c v)

/-- Evaluating the action of a compact point on the restricted dual gives the
ordinary contragredient action. -/
theorem restrictedDual_atPoint (p : Points) (t : Rdual) (v : V) :
    ev (atPoint p.ofConv (restrictedDualCoaction c hB) t) v =
      ev t (atPoint (p⁻¹).ofConv c v) := by
  let S := restrictedDualSubcomodule c hB
  let _ := restrictedDualCoaction c hB
  have he := atPoint_natural p.ofConv S.subtype.toLinearMap S.subtype.map_coact t
  change atPoint p.ofConv Cofree (t : Vdual ⊗[ℂ] B) =
    ((atPoint p.ofConv (restrictedDualCoaction c hB) t : Rdual) : Vdual ⊗[ℂ] B) at he
  change ε ((atPoint p.ofConv (restrictedDualCoaction c hB) t : Rdual) : Vdual ⊗[ℂ] B) v =
    ε (t : Vdual ⊗[ℂ] B) (atPoint (p⁻¹).ofConv c v)
  rw [← he, valueAt_cofree, (mem_restrictedDualSubspace c _).mp t.property]

section Lift

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (d : TauCeti.Comodule ℂ B X)
  (f : X →ₗ[ℂ] Module.Dual ℂ V)
  (hf : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (x : X) (v : V),
    f (atPoint p.ofConv d x) v = f x (atPoint (p⁻¹).ofConv c v))

include hf in
/-- A rationally equivariant map into the ordinary dual has a canonical lift to the restricted dual. -/
def restrictedDualLift :
    letI := d
    letI := restrictedDualCoaction c hB
    Hom ℂ B X Rdual := by
  let _ := d
  let _ := restrictedDualCoaction c hB
  let F : Hom ℂ B X (Vdual ⊗[ℂ] B) := cofreeLift (B := B) f
  refine F.codRestrict (restrictedDualSubcomodule c hB) ?_
  intro x
  apply (mem_restrictedDualSubspace c _).mpr
  intro p v
  have he : valueAt p (F x) = f (atPoint p.ofConv d x) := by
    change valueAt p (f.rTensor B (d.coact x)) = _
    rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  rw [he, show ε (F x) = f x from cofreeLift_counit (B := B) f x, hf]

@[simp] theorem restrictedDualLift_evaluation (x : X) :
    letI := d
    letI := restrictedDualCoaction c hB
    ev (restrictedDualLift c hB d f hf x) = f x := by
  let _ := d
  let _ := restrictedDualCoaction c hB
  exact cofreeLift_counit (B := B) f x

end Lift

section Transpose

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (d : TauCeti.Comodule ℂ B W)
  (F : letI := c; letI := d; Hom ℂ B V W)

include F in
/-- Precomposition with a rational map gives the transpose on restricted duals. -/
def restrictedDualTranspose :
    letI := restrictedDualCoaction d hB
    letI := restrictedDualCoaction c hB
    Hom ℂ B (RestrictedDual d hB) Rdual := by
  let _ := c
  let _ := d
  let _ := restrictedDualCoaction d hB
  let _ := restrictedDualCoaction c hB
  let f := F.toLinearMap.dualMap.comp (restrictedDualEvaluation d hB)
  refine restrictedDualLift (X := RestrictedDual d hB) c hB (restrictedDualCoaction d hB) f ?_
  intro p t v
  change restrictedDualEvaluation d hB (atPoint p.ofConv (restrictedDualCoaction d hB) t) (F v) =
    restrictedDualEvaluation d hB t (F (atPoint (p⁻¹).ofConv c v))
  rw [restrictedDual_atPoint]
  exact congrArg (restrictedDualEvaluation d hB t)
    (atPoint_natural (p⁻¹).ofConv F.toLinearMap F.map_coact v)

@[simp] theorem restrictedDualTranspose_evaluation (t : RestrictedDual d hB) (v : V) :
    letI := c
    letI := d
    letI := restrictedDualCoaction d hB
    letI := restrictedDualCoaction c hB
    ev (restrictedDualTranspose c hB d F t) v = restrictedDualEvaluation d hB t (F v) := by
  let _ := c
  let _ := d
  let _ := restrictedDualCoaction d hB
  let _ := restrictedDualCoaction c hB
  unfold restrictedDualTranspose
  rw [restrictedDualLift_evaluation]
  rfl

end Transpose

/-- On a finite-dimensional comodule all functionals are rational. -/
def restrictedDualFiniteEquiv [FiniteDimensional ℂ V] :
    Rdual ≃ₗ[ℂ] Vdual :=
  LinearEquiv.ofBijective ev ⟨restrictedDualEvaluation_injective c hB, by
    intro f
    let d := finiteDual c hB
    let h (p : Points) (z : Vdual) (v : V) :
        atPoint p.ofConv d z v = z (atPoint (p⁻¹).ofConv c v) :=
      finiteDual_atPoint c hB p z v
    let _ := d
    let _ := restrictedDualCoaction c hB
    exact ⟨restrictedDualLift c hB d LinearMap.id h f,
      restrictedDualLift_evaluation c hB d LinearMap.id h f⟩⟩

end ClassicalFPP.RationalComodule

