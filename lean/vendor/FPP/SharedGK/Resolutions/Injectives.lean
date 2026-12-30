import SharedGK.Modules.Basic
import SharedGK.LieInduction.Cofree
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Injectives for the abelian category of all algebraic joint actions. -/

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
namespace Langlands.HarishChandra.GK

universe u v
section
variable {K : Type} {g : Type v} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (H : HarishChandraPair K g) (W : Type u) [AddCommGroup W] [Module ℂ W]

/-- The right adjoint object for the underlying vector space. -/
abbrev cofree : GK.{max u v} H :=
  solutions H (⊤ : Submodule ℂ (FreeMonoid (K ⊕ g) → W))

variable {H W} {X Y : GK.{max u v} H}

/-- The unique map into the cofree object with the specified constant coefficient. -/
def cofreeLift (q : X.V →ₗ[ℂ] W) : X ⟶ cofree H W :=
  extend ⊤ q (fun _ ↦ Submodule.mem_top)

theorem cofreeLift_apply (q : X.V →ₗ[ℂ] W) (v : X.V) :
    evaluate H (⊤ : Submodule ℂ (FreeMonoid (K ⊕ g) → W)) (linear (cofreeLift q) v) = q v :=
  evaluate_extend ⊤ q (fun _ ↦ Submodule.mem_top) v

/-- Extend a linear map along the underlying injection and take its coefficients. -/
theorem cofree_injective : Injective (cofree H W) where
  factors {X Y} f i _ := by
    obtain ⟨p, hp⟩ := (linear i).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (injective i))
    let D : Submodule ℂ (FreeMonoid (K ⊕ g) → W) := ⊤
    let q : Y.V →ₗ[ℂ] W := (evaluate H D).comp ((linear f).comp p)
    refine ⟨cofreeLift q, solutions_hom_ext D (fun v ↦ ?_)⟩
    exact (cofreeLift_apply q (linear i v)).trans
      (congrArg (fun w ↦ evaluate H D (linear f w)) (LinearMap.congr_fun hp v))

theorem cofreeLift_mono (X : GK.{max u v} H) :
    Mono (cofreeLift (X := X) (LinearMap.id : X.V →ₗ[ℂ] X.V)) where
  right_cancellation {Y} f k h := by
    apply hom_ext
    refine LinearMap.ext fun v ↦ ?_
    let D : Submodule ℂ (FreeMonoid (K ⊕ g) → X.V) := ⊤
    have e := congrArg (fun a : Y ⟶ cofree H X.V ↦ evaluate H D (linear a v)) h
    exact (cofreeLift_apply (X := X) LinearMap.id (linear f v)).symm.trans
      (e.trans (cofreeLift_apply (X := X) LinearMap.id (linear k v)))

variable (H)

theorem enoughInjectives : EnoughInjectives (GK.{max u v} H) where
  presentation X := ⟨{
    J := cofree H X.V
    f := cofreeLift (X := X) LinearMap.id
    injective := cofree_injective
    mono := cofreeLift_mono X }⟩

end

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (H : HarishChandraPair K g)

instance instEnoughInjectives : EnoughInjectives (GK.{u} H) := enoughInjectives.{u,0} H

variable {H}

def injectiveResolution (X : GK.{u} H) : InjectiveResolution X :=
  InjectiveResolution.of X

end Langlands.HarishChandra.GK
