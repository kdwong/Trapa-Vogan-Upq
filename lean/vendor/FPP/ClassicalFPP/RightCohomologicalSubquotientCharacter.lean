import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.SectionFourZuckermanCentralAction
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

theorem coaction_eq_tmul_one_of_tangent_zero
    {A V : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    [AddCommGroup V] [Module ℂ V] (hA : AlgebraicPointsSeparate A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (d : TauCeti.Comodule ℂ A V) (v : V)
    (hv : ∀ D : AlgebraicGroupLieAlgebra ℂ A,
      LinearMap.tensorComponent (tangentFunctional A D) (d.coact v) = 0) :
    d.coact v = v ⊗ₜ[ℂ] (1 : A) := by
  letI := d
  letI : TauCeti.Comodule ℂ A ℂ := TauCeti.Comodule.trivial
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  have hf : f 1 = v := one_smul ℂ v
  have hLie (D : AlgebraicGroupLieAlgebra ℂ A) (c : ℂ) :
      f (lieAction (B := A) ℂ D c) = lieAction (B := A) V D (f c) := by
    have hzero : lieAction (B := A) ℂ D c = 0 := by
      change LinearMap.tensorComponent (tangentFunctional A D) (c ⊗ₜ[ℂ] (1 : A)) = 0
      rw [LinearMap.tensorComponent_tmul]
      have h : tangentFunctional A D 1 = 0 := by
        change Coalgebra.counit (D.val 1) = 0
        simp
      rw [h, zero_smul]
    rw [hzero, map_zero]
    change 0 = (lieAction (B := A) V D) (c • v)
    rw [map_smul]
    change 0 = c • LinearMap.tensorComponent (tangentFunctional A D) (d.coact v)
    rw [hv, smul_zero]
  have h := LinearMap.congr_fun (colinear_of_lieIntertwining_of_connected hA hconn f hLie)
    (1 : ℂ)
  change f.rTensor A ((1 : ℂ) ⊗ₜ[ℂ] (1 : A)) = d.coact (f 1) at h
  rw [LinearMap.rTensor_tmul, hf] at h
  exact h.symm

namespace CartanPair

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The adjoint coaction of a connected compact pair fixes the enveloping center. -/
theorem envelopingCenter_fixed_of_connected (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (hA : AlgebraicPointsSeparate A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (z : Subalgebra.center ℂ (U 𝔤)) :
    (EnvelopingCoaction.comodule P.adjoint P.preservesBracket).coact z.val =
      z.val ⊗ₜ[ℂ] (1 : A) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  apply coaction_eq_tmul_one_of_tangent_zero hA hconn
  intro D
  have h := EnvelopingCoaction.differential_adjoint P.adjoint P.preservesBracket
    D (P.inclusion D) (P.adjoint_differential D) z.val
  change LinearMap.tensorComponent (tangentFunctional A D)
    ((EnvelopingCoaction.comodule P.adjoint P.preservesBracket).coact z.val) = _ at h
  rw [h, Subalgebra.mem_center_iff.mp z.property (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion D)),
    sub_self]

end CartanPair

namespace SectionThree

/-- A pair subquotient inherits the infinitesimal character of its ambient module. -/
theorem _root_.ClassicalFPP.Representations.IsSubquotient.hasInfinitesimalCharacter
    {A g : Type u} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P} (h : Representations.IsSubquotient X Y)
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter Y.action χ) : HasInfinitesimalCharacter X.action χ := by
  have hmap {S T : Representations.{u} P} (f : S ⟶ T) (a : UniversalEnvelopingAlgebra ℂ g)
      (v : S.V) :
      Representations.linearMap f (UniversalEnvelopingAlgebra.lift ℂ S.action a v) =
        UniversalEnvelopingAlgebra.lift ℂ T.action a (Representations.linearMap f v) := by
    letI := S.envelopingModule
    letI := T.envelopingModule
    exact (Representations.envelopingLinearMap (Representations.morphism_intertwines f)).map_smul a v
  obtain ⟨S, i, p, hi, hp⟩ := h
  exact (hχ.of_injective (Representations.linearMap i) hi (hmap i)).of_surjective
    (Representations.linearMap p) hp (hmap p)

end SectionThree

namespace ProperThetaStableParabolic

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

set_option maxHeartbeats 2500000 in
/-- Normalized right cohomological induction and all its subquotients have
the ambient infinitesimal character given by the nilradical half-sum shift. -/
theorem rightCohomologicalSubquotient_hasInfinitesimalCharacter
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (Z : Representations.{u} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) (n : ℕ)
    {Y : Representations.{u} P.pairCoordinates}
    (hY : Representations.IsSubquotient Y (Q.rightCohomologicalInduction n Z)) :
    HasInfinitesimalCharacter Y.action (Q.C.centralCharacter (lam + Q.rhoU)) := by
  let M : Representations.{u} Q.ambientPair := Q.normalizedCoinduced.{u, u, u} Z
  let χ := Q.C.centralCharacter (lam + Q.rhoU)
  have hM : HasInfinitesimalCharacter M.action χ :=
    Q.normalizedCoinduced_hasInfinitesimalCharacter Z lam hZ
  have hχ := Representations.zuckermanDerived_hasInfinitesimalCharacter Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket (P.envelopingCenter_fixed_of_connected hA hconn)
    M χ hM n
  exact hY.hasInfinitesimalCharacter hχ

end ProperThetaStableParabolic

end ClassicalFPP
