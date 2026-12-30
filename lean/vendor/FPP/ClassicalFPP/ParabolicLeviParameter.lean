import ClassicalFPP.ParabolicLeviDerivedCartan

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerived_isKilling

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- The central summand of the Levi lies in the original Cartan. -/
def leviCenterCartanInclusion : Q.leviCenter →ₗ[ℂ] Q.C.h :=
  (Q.l.incl.toLinearMap.comp Q.leviCenter.incl.toLinearMap).codRestrict Q.C.h.toSubmodule
    fun z ↦ by
      let : Q.leviCartan.IsCartanSubalgebra := Q.leviCartan_isCartan
      exact Langlands.RootData.center_le_of_isCartanSubalgebra Q.leviCartan z.property

theorem leviCenterDerivedEquiv_symm_center (z : Q.leviCenter) :
    Q.leviCenterDerivedEquiv.symm (z : Q.l) = (z, 0) := by
  apply Q.leviCenterDerivedEquiv.injective
  change Q.leviCenterDerivedEquiv (Q.leviCenterDerivedEquiv.symm (z : Q.l)) =
    Q.leviCenterDerivedEquiv (z, 0)
  rw [Q.leviCenterDerivedEquiv.apply_symm_apply, Q.leviCenterDerivedEquiv_apply]
  simp

@[simp] theorem leviCenterProjection_incl (z : Q.leviCenter) :
    Q.leviCenterProjection (z : Q.l) = z :=
  congrArg Prod.fst (Q.leviCenterDerivedEquiv_symm_center z)

@[simp] theorem leviDerivedProjection_center (z : Q.leviCenter) :
    Q.leviDerivedProjection (z : Q.l) = 0 :=
  congrArg Prod.snd (Q.leviCenterDerivedEquiv_symm_center z)

theorem leviCartanProjection_split (x : Q.C.h) :
    Q.leviCenterCartanInclusion (Q.leviCenterProjection (j x)) +
      Q.leviDerivedCartanInclusion (Q.leviDerivedCartanProjection x) = x := by
  apply Subtype.ext
  exact congrArg (fun u : Q.l ↦ (u : 𝔤)) (Q.leviCenter_add_leviDerived (j x))

/-- A Cartan parameter is the sum of its restrictions to the two summands,
pulled back by their respective projections. -/
theorem leviParameter_split (lam : Module.Dual ℂ Q.C.h) :
    (lam.comp Q.leviDerivedCartanInclusion.toLinearMap).comp Q.leviDerivedCartanProjection +
      (lam.comp Q.leviCenterCartanInclusion).comp (Q.leviCenterProjection.comp j).toLinearMap =
        lam := by
  ext x
  change lam (Q.leviDerivedCartanInclusion (Q.leviDerivedCartanProjection x)) +
    lam (Q.leviCenterCartanInclusion (Q.leviCenterProjection (j x))) = lam x
  rw [add_comm, ← map_add, Q.leviCartanProjection_split]

@[simp] theorem rhoL_leviCenterCartanInclusion (z : Q.leviCenter) :
    Q.rhoL (Q.leviCenterCartanInclusion z) = 0 := by
  rw [Q.rhoL_eq_leviDerivedRho_comp]
  have hz : Q.leviDerivedCartanProjection (Q.leviCenterCartanInclusion z) = 0 := by
    apply Subtype.ext
    change Q.leviDerivedProjection (z : Q.l) = 0
    exact Q.leviDerivedProjection_center z
  have he := congrArg (fun t : Q.leviDerivedCartan ↦ Q.leviDerivedPositiveCartan.rho t) hz
  exact he.trans (map_zero Q.leviDerivedPositiveCartan.rho)

end ClassicalFPP.ProperThetaStableParabolic
