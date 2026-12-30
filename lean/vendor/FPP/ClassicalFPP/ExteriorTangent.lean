import ClassicalFPP.ExteriorActionProduct
import ClassicalFPP.RationalExteriorPower
import ClassicalFPP.RationalTangent

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.LieCochain

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Exterior powers intertwine the infinitesimal actions of compatible endomorphisms. -/
theorem exteriorAction_natural (f : V →ₗ[ℂ] W) (D : Module.End ℂ V) (E : Module.End ℂ W)
    (h : ∀ v, f (D v) = E (f v)) (n : ℕ) (z : ⋀[ℂ]^n V) :
    exteriorPower.map n f (exteriorAction D n z) =
      exteriorAction E n (exteriorPower.map n f z) := by
  let q := exteriorPower.map n f
  have e : q.comp (exteriorAction D n) = (exteriorAction E n).comp q := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, q, exteriorAction_apply, map_sum, exteriorPower.map_apply_ιMulti]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (Function.comp_update f v i (D (v i))).trans (by simp only [h, Function.comp_apply])
  exact LinearMap.congr_fun e z

end ClassicalFPP.LieCochain

namespace ClassicalFPP.RationalComodule

open ClassicalFPP.LieCochain

variable {B W : Type*} [CommRing B] [Bialgebra ℂ B] [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ B W) (D : AlgebraicGroupLieAlgebra ℂ B)

local notation "A" => ExteriorAlgebra ℂ W
local notation "j" => (ExteriorAlgebra.ι ℂ : W →ₗ[ℂ] A)

private abbrev tangent (V : Type*) [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ B V) :
    Module.End ℂ V :=
  letI := d
  coactComponent (tangentFunctional B D)

private theorem exteriorTangent_one : tangent D A (exteriorAlgebraComodule c) 1 = 0 := by
  change LinearMap.tensorComponent (tangentFunctional B D) (exteriorAlgebraCoact c 1) = 0
  have h : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  rw [map_one, Algebra.TensorProduct.one_def, LinearMap.tensorComponent_tmul, h, zero_smul]

private theorem exteriorTangent_generator (w : W) :
    tangent D A (exteriorAlgebraComodule c) (j w) = j (tangent D W c w) := by
  change LinearMap.tensorComponent (tangentFunctional B D) (exteriorAlgebraCoact c (j w)) = _
  rw [exteriorAlgebraCoact_ι, LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
  rfl

private theorem exteriorTangent_mul (x y : A) :
    tangent D A (exteriorAlgebraComodule c) (x * y) =
      tangent D A (exteriorAlgebraComodule c) x * y + x * tangent D A (exteriorAlgebraComodule c) y := by
  let _ := exteriorAlgebraComodule c
  change LinearMap.tensorComponent (tangentFunctional B D) (exteriorAlgebraCoact c (x * y)) = _
  rw [map_mul, tangent_component_mul]
  change _ * LinearMap.tensorComponent Coalgebra.counit (coact (C := B) y) +
    LinearMap.tensorComponent Coalgebra.counit (coact (C := B) x) * _ = _
  rw [counit_component, counit_component]
  rfl

private theorem exteriorTangent_ιMulti (n : ℕ) (v : Fin n → W) :
    tangent D A (exteriorAlgebraComodule c) (ExteriorAlgebra.ιMulti ℂ n v) =
      ∑ i, ExteriorAlgebra.ιMulti ℂ n (Function.update v i (tangent D W c (v i))) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, ExteriorAlgebra.ιMulti_zero_apply, exteriorTangent_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, exteriorTangent_mul, exteriorTangent_generator, ih, Fin.sum_univ_succ,
      ExteriorAlgebra.ιMulti_succ_apply, Finset.mul_sum]
    have hzero : Matrix.vecTail (Function.update v 0 (tangent D W c (v 0))) = Matrix.vecTail v := by
      funext i
      exact Function.update_of_ne (Fin.succ_ne_zero i) (tangent D W c (v 0)) v
    rw [Function.update_self, hzero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ExteriorAlgebra.ιMulti_succ_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    congr 2
    funext k
    by_cases h : k = i
    · subst k
      simp [Matrix.vecTail]
    · simp [Matrix.vecTail, Function.update_of_ne, h]

/-- Differentiating the rational exterior power gives the infinitesimal exterior action. -/
theorem differential_exteriorPower (n : ℕ) :
    tangent D (⋀[ℂ]^n W) (exteriorPowerComodule c n) = exteriorAction (tangent D W c) n := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply Subtype.ext
  let _ := exteriorPowerComodule c n
  let _ := exteriorAlgebraComodule c
  let L : Hom ℂ B (⋀[ℂ]^n W) A :=
    ⟨(⋀[ℂ]^n W).subtype, LinearMap.ext (exteriorPowerComodule_inclusion c n)⟩
  have e := differential_natural D L (exteriorPower.ιMulti ℂ n v)
  change ((tangent D (⋀[ℂ]^n W) (exteriorPowerComodule c n) (exteriorPower.ιMulti ℂ n v) :
    ⋀[ℂ]^n W) : A) = ((exteriorAction (tangent D W c) n (exteriorPower.ιMulti ℂ n v) : ⋀[ℂ]^n W) : A)
  rw [← show tangent D A (exteriorAlgebraComodule c) (ExteriorAlgebra.ιMulti ℂ n v) =
    ((tangent D (⋀[ℂ]^n W) (exteriorPowerComodule c n) (exteriorPower.ιMulti ℂ n v) : ⋀[ℂ]^n W) : A) from e,
    exteriorTangent_ιMulti, exteriorAction_apply]
  exact (map_sum (⋀[ℂ]^n W).subtype
    (fun i : Fin n ↦ exteriorPower.ιMulti ℂ n (Function.update v i (tangent D W c (v i)))) Finset.univ).symm

end ClassicalFPP.RationalComodule
