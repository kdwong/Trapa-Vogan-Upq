import ClassicalFPP.ParabolicLeviCartanSpecialization
import ClassicalFPP.ParabolicLeviParameter

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g w

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerived_isKilling leviDerivedCartan_isCartan

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "D" => Q.leviDerived
local notation "C_D" => Q.leviDerivedPositiveCartan
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- The inclusion of the derived Levi induces the inclusion of its enveloping center. -/
def includeLeviDerivedCenter : Z (U D) →ₐ[ℂ] Z (U Q.l) :=
  (envelopingCenterMapOfLieEquiv Q.leviCenterDerivedEquiv).comp includeSecondFactorOnCenter

@[simp] theorem includeLeviDerivedCenter_coe (z : Z (U D)) :
    (Q.includeLeviDerivedCenter z : U Q.l) = Umap (D).incl z.val := by
  let e := Q.leviCenterDerivedEquiv
  have h : e.toLieHom.comp (LieHom.inr ℂ Q.leviCenter D) = (D).incl := by
    apply LieHom.ext
    intro x
    change e (0, x) = (x : Q.l)
    rw [Q.leviCenterDerivedEquiv_apply]
    simp
  change ((Umap e.toLieHom).comp (Umap (LieHom.inr ℂ Q.leviCenter D))) z.val = _
  rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, h]

@[simp] theorem specializeLeviCenter_includeLeviDerivedCenter
    (η : Module.Dual ℂ Q.leviCenter) (z : Z (U D)) :
    Q.specializeLeviCenter η (Q.includeLeviDerivedCenter z) = z := by
  have h : Q.leviCenterDerivedEquiv.symm.toLieHom.comp (D).incl =
      LieHom.inr ℂ Q.leviCenter D := by
    apply LieHom.ext
    intro x
    apply Q.leviCenterDerivedEquiv.injective
    change Q.leviCenterDerivedEquiv (Q.leviCenterDerivedEquiv.symm (x : Q.l)) =
      Q.leviCenterDerivedEquiv (0, x)
    rw [Q.leviCenterDerivedEquiv.apply_symm_apply, Q.leviCenterDerivedEquiv_apply]
    simp
  have hcomp : (Umap Q.leviCenterDerivedEquiv.symm.toLieHom).comp (Umap (D).incl) =
      Umap (LieHom.inr ℂ Q.leviCenter D) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, h]
  apply Subtype.ext
  rw [specializeLeviCenter_coe, includeLeviDerivedCenter_coe]
  change specializeCentralFactor η
    (((Umap Q.leviCenterDerivedEquiv.symm.toLieHom).comp (Umap (D).incl)) z.val) = z.val
  rw [hcomp]
  exact DFunLike.congr_fun (specializeCentralFactor_comp_inr η) z.val

/-- The enveloping generator attached to an element of the Lie centre
is central, and the assignment is linear. -/
def leviCentralGenerator : Q.leviCenter →ₗ[ℂ] Z (U Q.l) :=
  ((ι ℂ : Q.l →ₗ⁅ℂ⁆ U Q.l).toLinearMap.comp Q.leviCenter.incl.toLinearMap).codRestrict
    (Z (U Q.l)).toSubmodule fun x ↦ by
    change ι ℂ (x : Q.l) ∈ Z (U Q.l)
    rw [Subalgebra.mem_center_iff]
    intro u
    change Commute u (ι ℂ (x : Q.l))
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» y =>
      have e := congrArg (ι ℂ) ((mem_maxTrivSubmodule ℂ Q.l Q.l (x : Q.l)).mp x.property y)
      rw [LieHom.map_lie, map_zero] at e
      exact sub_eq_zero.mp e
    | algebraMap c => exact Algebra.commutes c _
    | add a b ha hb => exact ha.add_left hb
    | mul a b ha hb => exact ha.mul_left hb

private theorem specializeLeviCenter_leviCentralGenerator
    (η : Module.Dual ℂ Q.leviCenter) (x : Q.leviCenter) :
    Q.specializeLeviCenter η (Q.leviCentralGenerator x) = algebraMap ℂ (Z (U D)) (η x) := by
  apply Subtype.ext
  rw [specializeLeviCenter_coe]
  change Q.specializeLeviEnveloping η (ι ℂ (x : Q.l)) = algebraMap ℂ (U D) (η x)
  rw [specializeLeviEnveloping_ι, Q.leviCenterProjection_incl, Q.leviDerivedProjection_center,
    map_zero, zero_add]

/-- When the Lie centre acts by a character, the enveloping action
factors through specialization of that central summand. -/
theorem lift_eq_derived_comp_specialize {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (η : Module.Dual ℂ Q.leviCenter)
    (hη : ∀ (z : Q.leviCenter) (v : V), σ (z : Q.l) v = η z • v) :
    lift ℂ σ = (lift ℂ (σ.comp Q.leviDerived.incl)).comp (Q.specializeLeviEnveloping η) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  change lift ℂ σ (ι ℂ x) v = lift ℂ (σ.comp Q.leviDerived.incl) (Q.specializeLeviEnveloping η (ι ℂ x)) v
  rw [lift_ι_apply, Q.specializeLeviEnveloping_ι, map_add, lift_ι_apply,
    AlgHom.commutes, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply]
  conv_lhs => rw [← Q.leviCenter_add_leviDerived x, map_add, LinearMap.add_apply, hη]
  exact add_comm _ _

section Character

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (lam : Module.Dual ℂ Q.C.h)
  (p : Z (U Q.l) →ₐ[ℂ] U Q.C.h)


/-- The restriction of a Levi infinitesimal character to the derived ideal
is the restriction of its shifted parameter. -/
theorem derived_hasInfinitesimalCharacter
  (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
    {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι ℂ (x : Q.l) * v})
  (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation (lam + Q.rhoL)).comp p)) :
    HasInfinitesimalCharacter (σ.comp (D).incl)
      ((C_D).centralCharacter (lam.comp Q.leviDerivedCartanInclusion.toLinearMap)) := by
  intro z v
  let η := lam.comp Q.leviCenterCartanInclusion
  let ν := lam.comp Q.leviDerivedCartanInclusion.toLinearMap
  have hsplit : ν.comp Q.leviDerivedCartanProjection +
      η.comp (Q.leviCenterProjection.comp j).toLinearMap = lam := Q.leviParameter_split lam
  have hc := Q.centralCharacter_specializeLeviCenter p hp η ν (Q.includeLeviDerivedCenter z)
  rw [Q.specializeLeviCenter_includeLeviDerivedCenter, hsplit] at hc
  have hl : lift ℂ (σ.comp (D).incl) = (lift ℂ σ).comp (Umap (D).incl) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, lift_ι_apply]
  have e := hχ (Q.includeLeviDerivedCenter z) v
  change lift ℂ σ ((Q.includeLeviDerivedCenter z : Z (U Q.l)) : U Q.l) v =
    cartanEnvelopingEvaluation (lam + Q.rhoL) (p (Q.includeLeviDerivedCenter z)) • v at e
  rw [Q.includeLeviDerivedCenter_coe, ← hc] at e
  change lift ℂ (σ.comp (D).incl) z.val v = _
  rw [hl, AlgHom.comp_apply]
  exact e

/-- The central directions act by the restriction of the Levi parameter to the center. -/
theorem leviCenter_acts_by_parameter
  (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
    {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι ℂ (x : Q.l) * v})
  (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation (lam + Q.rhoL)).comp p)) (x : Q.leviCenter) (v : V) :
    σ (x : Q.l) v = lam (Q.leviCenterCartanInclusion x) • v := by
  let η := lam.comp Q.leviCenterCartanInclusion
  let ν := lam.comp Q.leviDerivedCartanInclusion.toLinearMap
  have hsplit : ν.comp Q.leviDerivedCartanProjection +
      η.comp (Q.leviCenterProjection.comp j).toLinearMap = lam := Q.leviParameter_split lam
  have hc := Q.centralCharacter_specializeLeviCenter p hp η ν (Q.leviCentralGenerator x)
  rw [Q.specializeLeviCenter_leviCentralGenerator, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, hsplit] at hc
  have e := hχ (Q.leviCentralGenerator x) v
  change lift ℂ σ (ι ℂ (x : Q.l)) v =
    cartanEnvelopingEvaluation (lam + Q.rhoL) (p (Q.leviCentralGenerator x)) • v at e
  rw [lift_ι_apply, ← hc] at e
  exact e

end Character

variable [Q.ambientPair.Presentation]

/-- A module with Levi infinitesimal character has the corresponding derived
infinitesimal character and scalar action of the Levi center. -/
theorem hasLeviInfinitesimalCharacter_restrictions
    (X : Representations.{w} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hX : Q.HasLeviInfinitesimalCharacter X lam) :
    HasInfinitesimalCharacter (X.action.comp (D).incl)
      ((C_D).centralCharacter (lam.comp Q.leviDerivedCartanInclusion.toLinearMap)) ∧
    ∀ (x : Q.leviCenter) (v : X.V), X.action (x : Q.l) v =
      lam (Q.leviCenterCartanInclusion x) • v := by
  obtain ⟨p, hp, hχ⟩ := hX
  exact ⟨Q.derived_hasInfinitesimalCharacter X.action lam p hp hχ,
    Q.leviCenter_acts_by_parameter X.action lam p hp hχ⟩

end ClassicalFPP.ProperThetaStableParabolic
