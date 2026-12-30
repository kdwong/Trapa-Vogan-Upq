import ClassicalFPP.LieCochainNaturality
import ClassicalFPP.RelativeLieCohomology
import ClassicalFPP.ExteriorVolumeDuality
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct

variable {W U E : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E] {n : ℕ}

/-- Exterior chains with their coefficient space as the second factor. -/
abbrev Chains (W U : Type*) [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (n : ℕ) := (⋀[ℂ]^n W) ⊗[ℂ] U

local instance chainsAddCommGroup (n : ℕ) : AddCommGroup (Chains W U n) :=
  TensorProduct.addCommGroup

/-- The action on linear maps out of the coefficient space is negative precomposition. -/
def dualCoefficientAction (ρ : W →ₗ[ℂ] Module.End ℂ U) :
    W →ₗ[ℂ] Module.End ℂ (U →ₗ[ℂ] E) :=
  -((LinearMap.llcomp ℂ U U E).flip.comp ρ)

@[simp] theorem dualCoefficientAction_apply (ρ : W →ₗ[ℂ] Module.End ℂ U)
    (x : W) (f : U →ₗ[ℂ] E) (u : U) : dualCoefficientAction ρ x f u = -f (ρ x u) := rfl

theorem dualCoefficientAction_compatible (ρ : W →ₗ[ℂ] Module.End ℂ U)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
    (x y : W) (g : U →ₗ[ℂ] E) :
    dualCoefficientAction ρ x (dualCoefficientAction ρ y g) =
      dualCoefficientAction ρ (b x y) g + dualCoefficientAction ρ y (dualCoefficientAction ρ x g) := by
  apply LinearMap.ext
  intro u
  change -(-g (ρ y (ρ x u))) = -g (ρ (b x y) u) + -(-g (ρ x (ρ y u)))
  rw [hρ x y u, map_add]
  abel


/-- Evaluation of a linear map on exterior chains, as an alternating cochain. -/
def cochainOfMap (F : Chains W U n →ₗ[ℂ] E) : Cochain W (U →ₗ[ℂ] E) n :=
  ((F.compRight ℂ).comp (TensorProduct.mk ℂ (⋀[ℂ]^n W) U)).compAlternatingMap
    (exteriorPower.ιMulti ℂ n)

@[simp] theorem cochainOfMap_apply (F : Chains W U n →ₗ[ℂ] E) (v : Fin n → W) (u : U) :
    cochainOfMap F v u = F (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u) := rfl

private theorem eq_zero_of_cochainOfMap_eq_zero (F : Chains W U n →ₗ[ℂ] E)
    (h : cochainOfMap F = 0) : F = 0 := by
  apply TensorProduct.ext'
  intro x u
  let G : (⋀[ℂ]^n W) →ₗ[ℂ] E := F.comp ((TensorProduct.mk ℂ (⋀[ℂ]^n W) U).flip u)
  have e : G = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    exact congrArg (fun a : Cochain W (U →ₗ[ℂ] E) n ↦ a v u) h
  exact LinearMap.congr_fun e x

/-- The tensor and alternating universal properties identify maps out of exterior chains
with alternating cochains valued in linear maps out of the coefficient space. -/
def chainHomEquiv : (Chains W U n →ₗ[ℂ] E) ≃ₗ[ℂ] Cochain W (U →ₗ[ℂ] E) n := by
  let L : (Chains W U n →ₗ[ℂ] E) →ₗ[ℂ] Cochain W (U →ₗ[ℂ] E) n :=
    { toFun := cochainOfMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero L).mpr eq_zero_of_cochainOfMap_eq_zero, ?_⟩
  intro f
  refine ⟨TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv f), ?_⟩
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  change TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv f)
    (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u) = f v u
  rw [TensorProduct.lift.tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]


/-- The cochain given by the identity of the exterior chain space. -/
abbrev universalCochain (n : ℕ) : Cochain W (U →ₗ[ℂ] Chains W U n) n :=
  cochainOfMap (E := Chains W U n) (LinearMap.id : Chains W U n →ₗ[ℂ] Chains W U n)

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

/-- The Chevalley–Eilenberg boundary is obtained by evaluating the cochain differential
on the universal alternating map into exterior chains. -/
def boundary (n : ℕ) : Chains W U (n + 1) →ₗ[ℂ] Chains W U n :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv
    (differential (dualCoefficientAction (E := Chains W U n) ρ) b n (universalCochain n)))

theorem boundary_apply (v : Fin (n + 1) → W) (u : U) :
    boundary ρ b n (exteriorPower.ιMulti ℂ (n + 1) v ⊗ₜ[ℂ] u) =
      differential (dualCoefficientAction (E := Chains W U n) ρ) b n (universalCochain n) v u := by
  rw [boundary, TensorProduct.lift.tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- Evaluation identifies precomposition by the chain boundary with the cochain differential. -/
theorem cochainOfMap_boundary (hsk : ∀ x y, b y x = -b x y) (F : Chains W U n →ₗ[ℂ] E) :
    cochainOfMap (F.comp (boundary ρ b n)) =
      differential (dualCoefficientAction ρ) b n (cochainOfMap F) := by
  let c : (U →ₗ[ℂ] Chains W U n) →ₗ[ℂ] (U →ₗ[ℂ] E) := F.compRight ℂ
  have hc (x : W) (g : U →ₗ[ℂ] Chains W U n) :
      c (dualCoefficientAction (E := Chains W U n) ρ x g) = dualCoefficientAction (E := E) ρ x (c g) := by
    apply LinearMap.ext
    intro u
    change F (-g (ρ x u)) = -F (g (ρ x u))
    exact map_neg F _
  have he := differential_natural (dualCoefficientAction (E := E) ρ) b
    (dualCoefficientAction (E := Chains W U n) ρ) b
    hsk hsk LinearMap.id c (fun _ _ ↦ rfl) hc (universalCochain n)
  rw [AlternatingMap.compLinearMap_id, AlternatingMap.compLinearMap_id,
    show c.compAlternatingMap (universalCochain n) = cochainOfMap F from rfl] at he
  rw [← he]
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  rw [cochainOfMap_apply, LinearMap.comp_apply, boundary_apply]
  rfl

/-- The exterior chain boundary squares to zero. -/
theorem boundary_square_zero (hsk : ∀ x y, b y x = -b x y)
    (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
    (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z)) :
    (boundary ρ b n).comp (boundary ρ b (n + 1)) = 0 := by
  let I : Chains W U n →ₗ[ℂ] Chains W U n := LinearMap.id
  let ψ : W →ₗ[ℂ] Module.End ℂ (U →ₗ[ℂ] Chains W U n) := dualCoefficientAction ρ
  have h := differential_square_zero ψ b hsk (dualCoefficientAction_compatible ρ b hρ) hb n (universalCochain n)
  rw [← cochainOfMap_boundary ρ b hsk I, ← cochainOfMap_boundary ρ b hsk (I.comp (boundary ρ b n)),
    LinearMap.id_comp] at h
  apply (chainHomEquiv (W := W) (U := U) (E := Chains W U n) (n := n + 2)).injective
  rw [map_zero]
  exact h

end ClassicalFPP.LieCochain
