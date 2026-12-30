import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent

noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CyclicSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "extend" => UniversalEnvelopingAlgebra.lift ℂ r

/-- The orbit map of a vector for the universal enveloping algebra. -/
def orbit : U →ₗ[ℂ] V :=
  (LinearMap.applyₗ v).comp (extend).toLinearMap

theorem orbit_one : orbit r v 1 = v := by
  change (extend) 1 v = _
  rw [map_one, Module.End.one_apply]

theorem orbit_mul (a b : U) : orbit r v (a*b) = (extend) a (orbit r v b) := by
  change (extend) (a*b) v = _
  rw [map_mul]
  rfl

theorem orbit_generator (x : g) (a : U) :
    orbit r v (ι x * a) = r x (orbit r v a) := by
  rw [orbit_mul, UniversalEnvelopingAlgebra.lift_ι_apply]

theorem orbit_stable (x : g) (p : V) (hp : p ∈ LinearMap.range (orbit r v)) :
    r x p ∈ LinearMap.range (orbit r v) := by
  obtain ⟨a,rfl⟩ := hp
  exact ⟨ι x * a, orbit_generator r v x a⟩

theorem enveloping_stable (S : Submodule ℂ V) (hs : ∀ x, ∀ p ∈ S, r x p ∈ S)
    (a : U) : ∀ p ∈ S, (extend) a p ∈ S := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x => rw [UniversalEnvelopingAlgebra.lift_ι_apply]; exact hs x
  | algebraMap c =>
    intro p hp
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply]
    exact S.smul_mem _ hp
  | add a b ha hb =>
    intro p hp
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (ha p hp) (hb p hp)
  | mul a b ha hb =>
    intro p hp
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb p hp)

theorem least (S : Submodule ℂ V) (hv : v ∈ S) (hs : ∀ x, ∀ p ∈ S, r x p ∈ S) :
    LinearMap.range (orbit r v) ≤ S := by
  rintro _ ⟨a,rfl⟩
  exact enveloping_stable r S hs a v hv

local notation "W" => LinearMap.range (orbit r v)

/-- The given representation restricted to the cyclic subspace. -/
def action : g →ₗ⁅ℂ⁆ Module.End ℂ (W) where
  toFun x := (r x).restrict (orbit_stable r v x)
  map_add' x y := by
    ext1 p
    apply Subtype.ext
    exact congrArg (fun z : Module.End ℂ V ↦ z p) (map_add r x y)
  map_smul' c x := by
    ext1 p
    apply Subtype.ext
    exact congrArg (fun z : Module.End ℂ V ↦ z p) (map_smul r c x)
  map_lie' {x y} := by
    ext1 p
    apply Subtype.ext
    exact congrArg (fun z : Module.End ℂ V ↦ z p) (LieHom.map_lie r x y)

theorem action_apply (x : g) (p : W) : (action r v x p).val = r x p.val := rfl

def generator : W := ⟨v, 1, orbit_one r v⟩

theorem generator_val : (generator r v).val = v := rfl

theorem generator_nonzero (h : v ≠ 0) : generator r v ≠ 0 :=
  fun e ↦ h (congrArg Subtype.val e)

end ClassicalFPP.CyclicSpace
