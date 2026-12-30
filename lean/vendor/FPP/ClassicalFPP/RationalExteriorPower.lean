import ClassicalFPP.ExteriorComodule
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B W : Type*} [CommRing B] [Bialgebra ℂ B] [AddCommGroup W] [Module ℂ W]

local notation "A" => ExteriorAlgebra ℂ W
local notation "j" => (ExteriorAlgebra.ι ℂ : W →ₗ[ℂ] A)
local notation "D" => exteriorAlgebraCoact (W := W) (B := B)

private def exteriorInclusion (n : ℕ) :
    (⋀[ℂ]^n W) ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] B :=
  (⋀[ℂ]^n W).subtype.rTensor B

private theorem exteriorInclusion_mul {m n : ℕ}
    (x : (⋀[ℂ]^m W) ⊗[ℂ] B) (y : (⋀[ℂ]^n W) ⊗[ℂ] B) :
    exteriorInclusion (W := W) (B := B) (m + n)
      ((TensorProduct.lift wedgeProduct).rTensor B (tensorCombine (x ⊗ₜ[ℂ] y))) =
        exteriorInclusion m x * exteriorInclusion n y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hz]
  | tmul v a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hz]
    | tmul w b =>
      simp only [exteriorInclusion, tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lift.tmul, Algebra.TensorProduct.tmul_mul_tmul, Submodule.subtype_apply,
        wedgeProduct_coe]

private def firstExteriorInclusion : W →ₗ[ℂ] ⋀[ℂ]^1 W :=
  (j).codRestrict _ fun w ↦ by
    let v : Fin 1 → W := fun _ ↦ w
    have h := ExteriorAlgebra.ιMulti_range ℂ 1 (Set.mem_range_self (f := ExteriorAlgebra.ιMulti ℂ 1) v)
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one] at h
    exact h

variable (d : TauCeti.Comodule ℂ B W)

private theorem coact_ιMulti_mem (n : ℕ) (v : Fin n → W) :
    D d (ExteriorAlgebra.ιMulti ℂ n v) ∈ LinearMap.range (exteriorInclusion n) := by
  induction n with
  | zero =>
    refine ⟨exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] (1 : B), ?_⟩
    simp only [exteriorInclusion, LinearMap.rTensor_tmul, Submodule.subtype_apply,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, map_one,
      Algebra.TensorProduct.one_def]
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (Matrix.vecTail v)
    let y := firstExteriorInclusion.rTensor B (d.coact (v 0))
    have hy : exteriorInclusion 1 y = D d (j (v 0)) := by
      rw [exteriorAlgebraCoact_ι]
      change (⋀[ℂ]^1 W).subtype.rTensor B (firstExteriorInclusion.rTensor B (d.coact (v 0))) = _
      rw [← LinearMap.rTensor_comp_apply]
      rfl
    have hmem : exteriorInclusion 1 y * exteriorInclusion n x ∈
        LinearMap.range (exteriorInclusion (W := W) (B := B) (1 + n)) := by
      rw [← exteriorInclusion_mul y x]
      exact LinearMap.mem_range_self _ _
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, ← hy, ← hx]
    rw [← show (1 + n : ℕ) = n + 1 from Nat.one_add n]
    exact hmem

/-- A homogeneous exterior power is stable under the rational coaction. -/
abbrev exteriorPowerSubcomodule (n : ℕ) :
    letI := exteriorAlgebraComodule d
    TauCeti.Subcomodule ℂ B A := by
  letI := exteriorAlgebraComodule d
  refine TauCeti.Subcomodule.ofSubmodule (⋀[ℂ]^n W) ?_
  change (⋀[ℂ]^n W) ≤ (LinearMap.range (exteriorInclusion n)).comap (D d).toLinearMap
  calc
    (⋀[ℂ]^n W) = Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ n)) :=
      (exteriorPower.ιMulti_span_fixedDegree ℂ n W).symm
    _ ≤ _ := Submodule.span_le.mpr (by
      rintro _ ⟨v, rfl⟩
      exact coact_ιMulti_mem d n v)

/-- The rational coaction on the \(n\)-th exterior power. -/
@[implicit_reducible] def exteriorPowerComodule (n : ℕ) : TauCeti.Comodule ℂ B (⋀[ℂ]^n W) :=
  letI := exteriorAlgebraComodule d
  TauCeti.Subcomodule.instComodule (N := exteriorPowerSubcomodule d n)

theorem exteriorPowerComodule_inclusion (n : ℕ) (x : ⋀[ℂ]^n W) :
    (⋀[ℂ]^n W).subtype.rTensor B ((exteriorPowerComodule d n).coact x) =
      exteriorAlgebraCoact d (x : A) := by
  let _ := exteriorAlgebraComodule d
  exact TauCeti.Subcomodule.subtype_rTensor_coact (exteriorPowerSubcomodule d n) x

/-- Evaluating the coaction gives the exterior algebra map induced by the same point. -/
theorem exteriorAlgebra_atPoint (p : B →ₐ[ℂ] ℂ) (x : A) :
    atPoint p (exteriorAlgebraComodule d) x = ExteriorAlgebra.map (atPoint p d) x := by
  let P := (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ A) p)
  have hp : P.toLinearMap = LinearMap.tensorComponent p.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    change (Algebra.TensorProduct.rid ℂ ℂ A) (a ⊗ₜ[ℂ] p b) = _
    rw [Algebra.TensorProduct.rid_tmul, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply]
  have h : P.comp (exteriorAlgebraCoact d) = ExteriorAlgebra.map (atPoint p d) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro w
    change P (exteriorAlgebraCoact d (j w)) =
      ExteriorAlgebra.map (atPoint p d) (j w)
    rw [exteriorAlgebraCoact_ι, ExteriorAlgebra.map_apply_ι]
    change P.toLinearMap ((j).rTensor B (d.coact w)) = _
    rw [hp, LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  change LinearMap.tensorComponent p.toLinearMap (exteriorAlgebraCoact d x) = _
  rw [← hp]
  exact DFunLike.congr_fun h x

/-- Evaluation on a homogeneous power is the exterior power of the evaluated action. -/
theorem exteriorPower_atPoint (p : B →ₐ[ℂ] ℂ) (n : ℕ) :
    atPoint p (exteriorPowerComodule d n) = exteriorPower.map n (atPoint p d) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply Subtype.ext
  let L := (⋀[ℂ]^n W).subtype
  have h : L.rTensor B ∘ₗ (exteriorPowerComodule d n).coact =
      (exteriorAlgebraComodule d).coact ∘ₗ L := LinearMap.ext (exteriorPowerComodule_inclusion d n)
  have e := atPoint_natural p L h (exteriorPower.ιMulti ℂ n v)
  change L (atPoint p (exteriorPowerComodule d n) (exteriorPower.ιMulti ℂ n v)) =
    ((exteriorPower.map n (atPoint p d) (exteriorPower.ιMulti ℂ n v) : ⋀[ℂ]^n W) : A)
  rw [← e, exteriorAlgebra_atPoint, exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe]
  exact ExteriorAlgebra.map_apply_ιMulti _ _

/-- Exterior multiplication is a morphism of rational comodules. -/
theorem wedgeProduct_colinear (m n : ℕ) :
    letI := exteriorPowerComodule d m
    letI := exteriorPowerComodule d n
    let w : (⋀[ℂ]^m W) ⊗[ℂ] (⋀[ℂ]^n W) →ₗ[ℂ] (⋀[ℂ]^(m + n) W) :=
      TensorProduct.lift wedgeProduct
    (w.rTensor B).comp (tensor ℂ B (⋀[ℂ]^m W) (⋀[ℂ]^n W)).coact =
      (exteriorPowerComodule d (m + n)).coact.comp w := by
  let _ := exteriorPowerComodule d m
  let _ := exteriorPowerComodule d n
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, tensor_coact, tensorCoact_tmul, TensorProduct.lift.tmul]
  apply Module.Flat.rTensor_preserves_injective_linearMap
    (M := B) (⋀[ℂ]^(m + n) W).subtype Subtype.val_injective
  change exteriorInclusion (m + n)
    ((TensorProduct.lift wedgeProduct).rTensor B
      (tensorCombine ((exteriorPowerComodule d m).coact x ⊗ₜ[ℂ]
        (exteriorPowerComodule d n).coact y))) = _
  rw [exteriorInclusion_mul]
  unfold exteriorInclusion
  rw [exteriorPowerComodule_inclusion, exteriorPowerComodule_inclusion,
    exteriorPowerComodule_inclusion, wedgeProduct_coe, map_mul]

end ClassicalFPP.RationalComodule
