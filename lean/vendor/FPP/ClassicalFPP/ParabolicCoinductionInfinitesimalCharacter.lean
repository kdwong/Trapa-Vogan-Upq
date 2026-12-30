import ClassicalFPP.ParabolicCartanProjection
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter
import ClassicalFPP.ParabolicRhoShift
import ClassicalFPP.AlgebraicInductionCharacter

noncomputable section

open CategoryTheory ModuleCat LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Coinduction of an inflated Levi module acts on the ambient center
by composition with the relative opposite projection. -/
theorem envelopingCoinduced_hasInfinitesimalCharacter
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter σ χ) :
    HasInfinitesimalCharacter (EnvelopingCoinduction.action Q.q (σ.comp Q.projection))
      (χ.comp (ParabolicPBW.centralProjection Q)) := by
  let d := σ.comp Q.projection
  let j := inc Q.q.incl
  let e := inc (LieSubalgebra.inclusion Q.levi_le_parabolic)
  let : Module (U Q.q) V := Module.compHom V (lift d).toRingHom
  let W := ModuleCat.of (U Q.q) V
  let H := envelopingCoinduced Q.q d
  let N : Set (U Q.q) := Set.range fun x : Q.u ↦ ι (LieSubalgebra.inclusion Q.radical_le_parabolic x)
  have hproj (x : Q.u) : Q.projection (LieSubalgebra.inclusion Q.radical_le_parabolic x) = 0 :=
    (Q.projection_kernel _).mpr x.property
  have hn (n : U Q.q) (hn : n ∈ N) (w : W) : n • w = 0 := by
    obtain ⟨x, rfl⟩ := hn
    change (lift d) (ι (LieSubalgebra.inclusion Q.radical_le_parabolic x)) w = 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, hproj, map_zero, LinearMap.zero_apply]
  have he : (lift d).comp e = lift σ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change (lift d) (e (ι x)) = (lift σ) (ι x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, Q.projection_levis]
  have hj : j.comp e = inc Q.l.incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ Q.levi_le_parabolic
  have hact : lift (EnvelopingCoinduction.action Q.q d) = Algebra.lsmul ℂ ℂ H := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change lift (EnvelopingCoinduction.action Q.q d) (ι x) = (Algebra.lsmul ℂ ℂ H) (ι x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  intro z F
  let a := ParabolicPBW.centralProjection Q z
  have ha (w : W) : e a.val • w = algebraMap ℂ (U Q.q) (χ a) • w := by
    change (lift d) (e a.val) w = (lift d) (algebraMap ℂ (U Q.q) (χ a)) w
    rw [show (lift d) (e a.val) = (lift σ) a.val from DFunLike.congr_fun he a.val,
      (lift d).commutes]
    exact hχ a w
  have hz : (z : U 𝔤) - j (e a.val) ∈ Submodule.span ℂ {s : U 𝔤 | ∃ n ∈ N,
      ∃ t : U 𝔤, s = j n * t} := by
    rw [show j (e a.val) = inc Q.l.incl a.val from DFunLike.congr_fun hj a.val]
    refine (Submodule.span_mono ?_) (ParabolicPBW.central_projection_congruence Q z)
    rintro _ ⟨x, t, rfl⟩
    refine ⟨ι (LieSubalgebra.inclusion Q.radical_le_parabolic x), ⟨x, rfl⟩, t, ?_⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    rfl
  rw [hact]
  exact coextendScalars_central_scalar j W N hn z (e a.val) (χ a) ha hz F

/-- Pullback of a Levi central character along the relative projection
subtracts the nilradical half-sum from its Cartan parameter. -/
theorem leviCentralCharacter_comp_centralProjection
    (p : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Subalgebra.center ℂ (U Q.l), (z : U Q.l) -
      inc (LieSubalgebra.inclusion Q.cartan_le_levi) (p z) ∈
      Submodule.span ℂ {v : U Q.l |
        ∃ (x : LieSubalgebra.comap Q.l.incl
            (positiveRootSubalgebra Q.C.h Q.C.positiveElement)) (w : U Q.l),
          v = ι (x : Q.l) * w})
    (ν : Module.Dual ℂ Q.C.h) (ev : Q.C.h →ₗ⁅ℂ⁆ ℂ)
    (he : ∀ x, ev x = ((ν + Q.rhoU) + Q.rhoL) x) :
    ((lift ev).comp p).comp (ParabolicPBW.centralProjection Q) =
      Q.C.centralCharacter ν := by
  unfold PositiveCartan.centralCharacter
  rw [AlgHom.comp_assoc, Q.leviCartanProjection_comp_centralProjection p hp]
  congr 2
  apply LieHom.ext
  intro x
  rw [he, ← Q.shiftedCartan_eq]
  rfl


/-- The normalized Levi character pulls back to the ambient character
with the nilradical half-sum shift. -/
theorem exists_normalizedLevi_centralCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) :
    ∃ χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacter (Q.leviDeterminantTwist Z.action) χ ∧
      χ.comp (ParabolicPBW.centralProjection Q) = Q.C.centralCharacter (lam + Q.rhoU) := by
  obtain ⟨p, hp, hscalar⟩ := Q.determinantPowerLevi_hasLeviInfinitesimalCharacter Z lam 1 hZ
  let σ := Q.leviDeterminantTwist Z.action
  have ha : (Q.determinantPowerLevi Z 1).action = σ := by
    apply LieHom.ext
    intro x
    apply LinearMap.ext
    intro (v : Z.V)
    change characterTwistAt Z.V Z.action Q.leviRhoUCharacter (2 * (↑(1 : ℕ) : ℂ)) x v =
      Q.leviDeterminantTwist Z.action x v
    rw [characterTwistAt_apply, Q.leviDeterminantTwist_apply]
    have he : (2 * (↑(1 : ℕ) : ℂ)) * Q.leviRhoUCharacter x = Q.determinantTrace x := by
      change (2 * (↑(1 : ℕ) : ℂ)) * ((1 / 2 : ℂ) * Q.determinantTrace x) = Q.determinantTrace x
      simp only [Nat.cast_one, mul_one]
      ring
    rw [he]
    rfl
  rw [ha] at hscalar
  have hparam : lam + (2 * (↑(1 : ℕ) : ℂ)) • Q.rhoU = (lam + Q.rhoU) + Q.rhoU := by
    simp only [Nat.cast_one, mul_one, two_smul]
    abel
  rw [hparam] at hscalar
  exact ⟨_, hscalar, Q.leviCentralCharacter_comp_centralProjection p hp (lam + Q.rhoU) _ (fun _ ↦ rfl)⟩


set_option maxHeartbeats 480000 in
/-- The full normalized enveloping coinduction has the ambient
infinitesimal character shifted by the nilradical half-sum. -/
theorem normalizedEnvelopingCoinduced_hasInfinitesimalCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) :
    HasInfinitesimalCharacter (EnvelopingCoinduction.action Q.q (Q.normalizedParabolic Z).action)
      (Q.C.centralCharacter (lam + Q.rhoU)) := by
  obtain ⟨χ, hχ, he⟩ := Q.exists_normalizedLevi_centralCharacter Z lam hZ
  have h := Q.envelopingCoinduced_hasInfinitesimalCharacter (Q.leviDeterminantTwist Z.action) χ hχ
  rw [he] at h
  exact h

end ClassicalFPP.ProperThetaStableParabolic
