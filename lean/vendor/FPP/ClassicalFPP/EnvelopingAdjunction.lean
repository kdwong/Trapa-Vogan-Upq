import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicEnvelopingComparison

noncomputable section

open ModuleCat Langlands.RealCoveringGroups

namespace ClassicalFPP.EnvelopingCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

private theorem enveloping_intertwines {h : Type*} [LieRing h] [LieAlgebra ℂ h]
    (j : h →ₗ⁅ℂ⁆ g) {a : g →ₗ⁅ℂ⁆ Module.End ℂ W} {d : h →ₗ⁅ℂ⁆ Module.End ℂ V}
    {f : W →ₗ[ℂ] V} (hf : ∀ x w, f (a (j x) w) = d x (f w)) (u : U h) (w : W) :
    f (ρ a (inc j u) w) = ρ d u (f w) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing w with
  | «ι» x => simpa only [TauCeti.UniversalEnvelopingAlgebra.map_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply] using hf x w
  | algebraMap c => rw [(inc j).commutes, (ρ a).commutes, (ρ d).commutes]; exact f.map_smul c w
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | mul u v hu hv => simp only [map_mul, Module.End.mul_apply, hu, hv]

variable (p : LieSubalgebra ℂ g) (d : p →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "H" => envelopingCoinduced p d

instance module : Module ℂ H := Module.compHom H (algebraMap ℂ (U g))

instance scalarTower : IsScalarTower ℂ (U g) H where
  smul_assoc c u F := by
    change (c • u) • F = algebraMap ℂ (U g) c • (u • F)
    rw [Algebra.smul_def, mul_smul]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
/-- Right multiplication on the argument gives the ambient Lie action. -/
abbrev action : g →ₗ⁅ℂ⁆ Module.End ℂ H :=
  (Algebra.lsmul ℂ ℂ H : U g →ₐ[ℂ] Module.End ℂ H).toLieHom.comp ι

theorem action_apply (x : g) (F : H) (u : U g) : action p d x F u = F (u * ι x) := rfl

theorem eval_mul (F : H) (u : U p) (v : U g) :
    F (inc p.incl u * v) = ρ d u (F v) := by
  let _ := Module.compHom V (ρ d).toRingHom
  exact (CoextendScalars.equiv (inc p.incl).toRingHom (ModuleCat.of (U p) V) F).map_smul u v

/-- Evaluation at the enveloping unit. -/
def counit : H →ₗ[ℂ] V where
  toFun F := F (1 : U g)
  map_add' _ _ := rfl
  map_smul' c F := by
    change F ((1 : U g) * algebraMap ℂ (U g) c) = c • F (1 : U g)
    rw [one_mul]
    have e := eval_mul p d F (algebraMap ℂ (U p) c) 1
    rw [(inc p.incl).commutes, (ρ d).commutes, mul_one] at e
    exact e

theorem counit_intertwines (x : p) (F : H) :
    counit p d (action p d (x : g) F) = d x (counit p d F) := by
  have e := eval_mul p d F (ι x) 1
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, mul_one, UniversalEnvelopingAlgebra.lift_ι_apply] at e
  have h := congrArg (fun u : U g ↦ F u) (one_mul (ι (x : g)))
  exact h.trans e

variable (a : g →ₗ⁅ℂ⁆ Module.End ℂ W) (f : W →ₗ[ℂ] V)
  (hf : ∀ x : p, ∀ w : W, f (a (x : g) w) = d x (f w))

include hf in
private def fromRestriction (w : W) : H := by
  let _ := Module.compHom V (ρ d).toRingHom
  refine (CoextendScalars.equiv (inc p.incl).toRingHom (ModuleCat.of (U p) V)).symm ?_
  refine
    { toFun := fun u ↦ f (ρ a (u : U g) w)
      map_add' := ?_
      map_smul' := ?_ }
  · intro u v
    change U g at u v
    change f (ρ a ((u : U g) + (v : U g)) w) = f (ρ a (u : U g) w) + f (ρ a (v : U g) w)
    simp only [map_add, LinearMap.add_apply]
  · intro u v
    change U g at v
    change f (ρ a (inc p.incl u * (v : U g)) w) = ρ d u (f (ρ a (v : U g) w))
    rw [map_mul, Module.End.mul_apply, enveloping_intertwines p.incl hf]

/-- The lift in the enveloping adjunction, viewed as a complex linear map. -/
def lift : W →ₗ[ℂ] H where
  toFun := fromRestriction p d a f hf
  map_add' w z := by
    let _ := Module.compHom V (ρ d).toRingHom
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro u
    change U g at u
    change f (ρ a (u : U g) (w + z)) = f (ρ a (u : U g) w) + f (ρ a (u : U g) z)
    simp only [map_add]
  map_smul' c w := by
    let _ := Module.compHom V (ρ d).toRingHom
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro u
    change U g at u
    change f (ρ a (u : U g) (c • w)) = f (ρ a ((u : U g) * algebraMap ℂ (U g) c) w)
    rw [map_mul, Module.End.mul_apply, (ρ a).commutes]
    rfl

theorem lift_apply (w : W) (u : U g) : lift p d a f hf w u = f (ρ a u w) := rfl

theorem lift_intertwines (x : g) (w : W) :
    lift p d a f hf (a x w) = action p d x (lift p d a f hf w) := by
  let _ := Module.compHom V (ρ d).toRingHom
  apply CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change U g at u
  change f (ρ a (u : U g) (a x w)) = f (ρ a ((u : U g) * ι x) w)
  rw [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply]

theorem counit_lift (w : W) : counit p d (lift p d a f hf w) = f w := by
  change lift p d a f hf w (1 : U g) = _
  rw [lift_apply, map_one, Module.End.one_apply]

theorem lift_unique {F : W →ₗ[ℂ] H}
    (hF : ∀ x w, F (a x w) = action p d x (F w))
    (he : ∀ w, counit p d (F w) = f w) : F = lift p d a f hf := by
  let _ := Module.compHom V (ρ d).toRingHom
  have hu (u : U g) (w : W) : F (ρ a u w) = u • F w := by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing w with
    | «ι» x => rw [UniversalEnvelopingAlgebra.lift_ι_apply]; exact hF x w
    | algebraMap c =>
      rw [(ρ a).commutes]
      exact F.map_smul c w
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_smul]
    | mul u v hu hv => simp only [map_mul, Module.End.mul_apply, hu, hv, mul_smul]
  apply LinearMap.ext
  intro w
  apply CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change U g at u
  have h := congrArg (fun z : H ↦ z (1 : U g)) (hu u w)
  change (counit p d) (F (ρ a u w)) = F w ((1 : U g) * u) at h
  rw [he] at h
  change F w u = f (ρ a u w)
  exact (congrArg (fun z : U g ↦ F w z) (one_mul u)).symm.trans h.symm

end ClassicalFPP.EnvelopingCoinduction

