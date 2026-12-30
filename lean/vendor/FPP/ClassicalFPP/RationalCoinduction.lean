import ClassicalFPP.RationalAdjunction
import ClassicalFPP.EnvelopingAdjunction
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.ParabolicRationalNormalization
import ClassicalFPP.ZuckermanComplex

noncomputable section

open scoped TensorProduct

set_option maxHeartbeats 900000

namespace ClassicalFPP.RationalCoinduction

universe b g v

variable {B : Type b} {𝔤 : Type g} [CommRing B] [Bialgebra ℂ B]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (p : LieSubalgebra ℂ 𝔤)
  {P : GKCoordinates B 𝔤} [P.Presentation] {Q : GKCoordinates B p} [Q.Presentation]
  (Z : Representations.{max b g v} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "d" => EnvelopingCoinduction.action p Z.action
local notation "e" => EnvelopingCoinduction.counit p Z.action

/-- The rational algebraic parabolic coinduced module. -/
abbrev coinduced : Representations.{max b g v} P :=
  RationalAdjunction.module.{b, max g v} Z hP d e LinearMap.id

/-- Evaluation at the enveloping unit in rational Lie coinduction. -/
def evaluation : (coinduced.{b, g, v} p Z hP).V →ₗ[ℂ] Z.V :=
  RationalAdjunction.counit.{b, max g v} Z hP d e LinearMap.id

theorem evaluation_isCounit :
    Representations.IntertwinesRestriction (P := P) (Q := Q) p.incl LinearMap.id
      (coinduced.{b, g, v} p Z hP) Z (evaluation.{b, g, v} p Z hP) ∧
      ∀ (Y : Representations.{max b g v} P) (f : Y.V →ₗ[ℂ] Z.V),
        Representations.IntertwinesRestriction p.incl LinearMap.id Y Z f →
        ∃! F : Y.V →ₗ[ℂ] (coinduced.{b, g, v} p Z hP).V,
          Y.Intertwines (coinduced.{b, g, v} p Z hP) F ∧ (evaluation.{b, g, v} p Z hP).comp F = f := by
  unfold evaluation
  constructor
  · exact RationalAdjunction.counit_intertwines.{b, max g v} (P := P) Z hP d e LinearMap.id p.incl
      (EnvelopingCoinduction.counit_intertwines p Z.action)
  · intro Y f hf
    apply RationalAdjunction.existsUnique_lift.{b, max g v} (P := P) Z hP d e LinearMap.id p.incl Y f hf
    refine ⟨EnvelopingCoinduction.lift p Z.action Y.action f hf.1, ⟨?_, ?_⟩, ?_⟩
    · exact EnvelopingCoinduction.lift_intertwines p Z.action Y.action f hf.1
    · exact LinearMap.ext (EnvelopingCoinduction.counit_lift p Z.action Y.action f hf.1)
    · intro F hF
      exact EnvelopingCoinduction.lift_unique p Z.action Y.action f hf.1 hF.1
        (LinearMap.congr_fun hF.2)

theorem isCoinduced :
    Representations.IsCoinduced (P := P) (Q := Q) p.incl Z (coinduced.{b, g, v} p Z hP) :=
  ⟨evaluation.{b, g, v} p Z hP, evaluation_isCounit.{b, g, v} p Z hP⟩

end ClassicalFPP.RationalCoinduction

namespace ClassicalFPP.Representations

universe a v

variable {A : Type a} {B g : Type*} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (Z : Representations.{max a v} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (r : A →ₗ[ℂ] B)

/-- The rational right adjoint to changing the compact group at fixed Lie algebra. -/
abbrev zuckermanModule : Representations.{max a v} P :=
  RationalAdjunction.module Z hP Z.action LinearMap.id r

abbrev zuckermanCounit : (Z.zuckermanModule hP r).V →ₗ[ℂ] Z.V :=
  RationalAdjunction.counit Z hP Z.action LinearMap.id r

theorem isZuckerman_zuckermanModule :
    IsZuckerman r Z (Z.zuckermanModule hP r) (Z.zuckermanCounit hP r) := by
  refine ⟨RationalAdjunction.counit_intertwines Z hP Z.action LinearMap.id r LieHom.id
    (fun _ _ ↦ rfl), ?_⟩
  intro Y f hf
  apply RationalAdjunction.existsUnique_lift Z hP Z.action LinearMap.id r LieHom.id Y f hf
  exact ⟨f, ⟨hf.1, rfl⟩, fun F hF ↦ (LinearMap.id_comp F).symm.trans hF.2⟩

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{max a g v} Q.leviPair)

/-- The normalized right parabolic inducing module with its rational compact action. -/
abbrev normalizedCoinduced : Representations.{max a g v} Q.ambientPair :=
  RationalCoinduction.coinduced.{a, g, v} Q.q (Q.normalizedParabolic Z) Q.ambient_preservesBracket

theorem normalizedCoinduced_isCoinduced :
    Representations.IsCoinduced Q.q.incl (Q.normalizedParabolic Z) (Q.normalizedCoinduced Z) :=
  RationalCoinduction.isCoinduced.{a, g, v} Q.q (Q.normalizedParabolic Z) Q.ambient_preservesBracket

omit [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [P.pairCoordinates.Presentation] in
theorem _root_.ClassicalFPP.CartanPair.preservesBracket : EnvelopingCoaction.PreservesBracket P.pairCoordinates.adjoint := by
  intro x y
  let _ := P.adjoint
  let _ := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀) (ℂ ⊗[ℝ] g₀)
  obtain ⟨F, hF⟩ := P.adjoint_bracket
  have h := F.map_coact_apply (x ⊗ₜ[ℂ] y)
  change F.toLinearMap.rTensor _ ((TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₀)
    (ℂ ⊗[ℝ] g₀) (ℂ ⊗[ℝ] g₀)).coact (x ⊗ₜ[ℂ] y)) =
      P.adjoint.coact (F.toLinearMap (x ⊗ₜ[ℂ] y)) at h
  rw [hF, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul] at h
  exact h.symm

end ClassicalFPP.ProperThetaStableParabolic
