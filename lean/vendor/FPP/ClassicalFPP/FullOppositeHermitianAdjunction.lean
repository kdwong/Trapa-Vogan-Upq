import ClassicalFPP.ParabolicEnvelopingHermitianDual
import ClassicalFPP.ParabolicPairConjugation

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal) (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "W" => Q.oppositeInducedPair Z
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Z.action.comp Q.oppositeLeviProjection)
local notation "γ" => Q.ambientPairConjugation hP
local notation "Ind" =>
  compactLieInducedModule Q.oppositeParabolic (LieHom.comp (Representations.action Z) Q.oppositeLeviProjection)
local notation "S" => FullHermitianDual Ind
local notation "Φ" => Q.oppositeEnvelopingHermitianDualEquiv Z.action
local notation "d" => Q.parabolicHermitianDualAction Z.action
local notation "dual" => fullHermitianDualAction (Representations.action W) (PairConjugation.lie γ) (PairConjugation.bracket γ)

theorem oppositeHermitianDualEquiv_action (x : 𝔤) (s : S) :
    Φ (dual x s) = EnvelopingCoinduction.action Q.q d x (Φ s) := by
  have h : dual x s =
      envelopingHermitianDualAction (g₀ := g₀) (Algebra.lsmul ℂ ℂ Ind)
        (UniversalEnvelopingAlgebra.ι ℂ x) s := by
    apply LinearMap.ext
    intro w
    let v : Ind := w
    change -s (UniversalEnvelopingAlgebra.ι ℂ (complexificationConjugation g₀ x) • v) =
      s (complexEnvelopingAdjoint g₀ (UniversalEnvelopingAlgebra.ι ℂ x) • v)
    rw [complexEnvelopingAdjoint_ι, neg_smul, map_neg]
  exact (congrArg (Φ) h).trans (Q.oppositeEnvelopingHermitianDualEquiv_intertwines Z.action x s)

private theorem oppositeHermitianDualEquiv_counit (s : S) (v : Z.V) :
    EnvelopingCoinduction.counit Q.q d (Φ s) v = s (j v) := by
  change Φ s (1 : UniversalEnvelopingAlgebra ℂ 𝔤) v = _
  rw [Q.oppositeEnvelopingHermitianDualEquiv_apply, complexEnvelopingAdjoint_one, one_smul]

variable {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
  (a : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ Y) (f : Y →ₗ[ℂ] FullHermitianDual Z.V)
  (hf : ∀ (x : Q.q) (y : Y),
    f (a (x : ℂ ⊗[ℝ] g₀) y) = Q.parabolicHermitianDualAction Z.action x (f y))

include a f hf

/-- The full Hermitian dual of opposite induction has the coinduction lifting property. -/
def fullOppositeHermitianLift : Y →ₗ[ℂ] S :=
  (Φ).symm.toLinearMap.comp (EnvelopingCoinduction.lift Q.q d a f hf)

private theorem fullOppositeHermitianLift_equiv (y : Y) :
    Φ (Q.fullOppositeHermitianLift Z a f hf y) = EnvelopingCoinduction.lift Q.q d a f hf y :=
  (Φ).apply_symm_apply _

theorem fullOppositeHermitianLift_generator (y : Y) (v : Z.V) :
    Q.fullOppositeHermitianLift Z a f hf y (j v) = f y v := by
  calc
    _ = EnvelopingCoinduction.counit Q.q d (Φ (Q.fullOppositeHermitianLift Z a f hf y)) v :=
      (Q.oppositeHermitianDualEquiv_counit Z _ v).symm
    _ = EnvelopingCoinduction.counit Q.q d (EnvelopingCoinduction.lift Q.q d a f hf y) v :=
      congrArg (fun F ↦ EnvelopingCoinduction.counit Q.q d F v)
        (Q.fullOppositeHermitianLift_equiv Z a f hf y)
    _ = _ := LinearMap.congr_fun (EnvelopingCoinduction.counit_lift Q.q d a f hf y) v

theorem fullOppositeHermitianLift_action (x : 𝔤) (y : Y) :
    Q.fullOppositeHermitianLift Z a f hf (a x y) =
      dual x (Q.fullOppositeHermitianLift Z a f hf y) := by
  apply (Φ).injective
  calc
    _ = EnvelopingCoinduction.lift Q.q d a f hf (a x y) :=
      Q.fullOppositeHermitianLift_equiv Z a f hf _
    _ = EnvelopingCoinduction.action Q.q d x (EnvelopingCoinduction.lift Q.q d a f hf y) :=
      EnvelopingCoinduction.lift_intertwines Q.q d a f hf x y
    _ = EnvelopingCoinduction.action Q.q d x (Φ (Q.fullOppositeHermitianLift Z a f hf y)) :=
      congrArg (EnvelopingCoinduction.action Q.q d x) (Q.fullOppositeHermitianLift_equiv Z a f hf y).symm
    _ = _ := (Q.oppositeHermitianDualEquiv_action hP Z x _).symm

theorem fullOppositeHermitianLift_unique {F : Y →ₗ[ℂ] S}
    (hF : ∀ x y, F (a x y) = dual x (F y))
    (he : ∀ y v, F y (j v) = f y v) :
    F = Q.fullOppositeHermitianLift Z a f hf := by
  let G := (Φ).toLinearMap.comp F
  have h : G = EnvelopingCoinduction.lift Q.q d a f hf := by
    apply EnvelopingCoinduction.lift_unique Q.q d a f hf
    · intro x y
      exact (congrArg (Φ) (hF x y)).trans (Q.oppositeHermitianDualEquiv_action hP Z x (F y))
    · intro y
      apply LinearMap.ext
      intro v
      exact (Q.oppositeHermitianDualEquiv_counit Z (F y) v).trans (he y v)
  apply LinearMap.ext
  intro y
  apply (Φ).injective
  exact (LinearMap.congr_fun h y).trans (Q.fullOppositeHermitianLift_equiv Z a f hf y).symm

end ClassicalFPP.ProperThetaStableParabolic
