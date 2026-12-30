import ClassicalFPP.ParabolicCoinductionInfinitesimalCharacter
import ClassicalFPP.ParabolicInductionComparison

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

/-- On a vector annihilated by the opposite nilradical, the relative central
projection acts in the same way as the original ambient central element. -/
theorem oppositePrimitive_centralProjection_smul
    {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (U 𝔤) V]
    [IsScalarTower ℂ (U 𝔤) V] (m : V)
    (hm : ∀ x : Q.oppositeRadical, ι (x : 𝔤) • m = 0)
    (z : Subalgebra.center ℂ (U 𝔤)) :
    inc Q.l.incl (ParabolicPBW.centralProjection Q z).val • m = z.val • m := by
  have h := ParabolicPBW.central_projection_opposite_congruence Q z
  have hkill (a : U 𝔤) (ha : a ∈ ParabolicPBW.oppositeRadicalLeftIdeal Q) : a • m = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, w, rfl⟩
      rw [mul_smul, hm, smul_zero]
    · exact zero_smul _ _
    · intro a b _ _ ha hb
      rw [add_smul, ha, hb, add_zero]
    · intro c a _ ha
      rw [smul_assoc, ha, smul_zero]
  have hz := hkill _ h
  change (z.val - inc Q.l.incl (ParabolicPBW.centralProjection Q z).val) • m = 0 at hz
  rw [sub_smul, sub_eq_zero] at hz
  exact hz.symm

/-- The Levi central character of a nonzero opposite-nilradical invariant
vector pulls back to its ambient central character. -/
theorem oppositePrimitive_projectedCharacter_eq
    {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (U 𝔤) V]
    [IsScalarTower ℂ (U 𝔤) V] (m : V) (hm₀ : m ≠ 0)
    (hm : ∀ x : Q.oppositeRadical, ι (x : 𝔤) • m = 0)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ)
    (ξ : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] ℂ)
    (hχ : ∀ a : Subalgebra.center ℂ (U Q.l), inc Q.l.incl a.val • m = χ a • m)
    (hξ : ∀ z : Subalgebra.center ℂ (U 𝔤), z.val • m = ξ z • m) :
    χ.comp (ParabolicPBW.centralProjection Q) = ξ := by
  apply AlgHom.ext
  intro z
  exact (smul_left_injective ℂ hm₀)
    ((hχ _).symm.trans ((Q.oppositePrimitive_centralProjection_smul m hm z).trans (hξ z)))

/-- On induction from the opposite parabolic the ambient center acts through
the relative projection to the Levi center. -/
theorem oppositeEnvelopingInduced_hasInfinitesimalCharacter
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter σ χ) :
    HasInfinitesimalCharacter (RationalInduction.action Q.oppositeParabolic
      (σ.comp Q.oppositeLeviProjection)) (χ.comp (ParabolicPBW.centralProjection Q)) := by
  let d := σ.comp Q.oppositeLeviProjection
  let I := compactLieInducedModule Q.oppositeParabolic d
  let j := compactLieInducedGenerator Q.oppositeParabolic d
  have hle : Q.l ≤ Q.oppositeParabolic :=
    show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_left
  let e := LieSubalgebra.inclusion hle
  have he (x : Q.l) : Q.oppositeLeviProjection (e x) = x := by
    apply Q.oppositeLeviProjection_apply (e x) x 0
    simp [e]
  have hLift : (lift d).comp (inc e) = lift σ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change (lift d) (inc e (ι x)) = (lift σ) (ι x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, he]
  have hinc : (inc Q.oppositeParabolic.incl).comp (inc e) = inc Q.l.incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ hle
  have hlevi (a : U Q.l) (v : V) : inc Q.l.incl a • j v = j (lift σ a v) := by
    rw [← DFunLike.congr_fun hinc a, AlgHom.comp_apply, compactLieInducedGenerator_balanced]
    exact congrArg j (DFunLike.congr_fun (DFunLike.congr_fun hLift a) v)
  have hrad (x : Q.oppositeRadical) (v : V) : ι (x : 𝔤) • j v = 0 := by
    have hle' : Q.oppositeRadical ≤ Q.oppositeParabolic :=
      show Q.oppositeRadical.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_right
    let x' : Q.oppositeParabolic := ⟨x.val, hle' x.property⟩
    have hx : Q.oppositeLeviProjection x' = 0 := Q.oppositeLeviProjection_apply x' 0 x (by
      change x.val = 0 + x.val
      rw [zero_add])
    have hh := compactLieInducedGenerator_intertwines Q.oppositeParabolic d x' v
    simpa only [j, d, LieHom.comp_apply, hx, map_zero, LinearMap.zero_apply] using hh
  have hact : lift (RationalInduction.action Q.oppositeParabolic d) = Algebra.lsmul ℂ ℂ I := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change lift (RationalInduction.action Q.oppositeParabolic d) (ι x) = (Algebra.lsmul ℂ ℂ I) (ι x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  intro z w
  rw [hact]
  let a := ParabolicPBW.centralProjection Q z
  change z.val • w = χ a • w
  have hgen (v : V) : z.val • j v = χ a • j v := by
    rw [← Q.oppositePrimitive_centralProjection_smul (j v) (fun x ↦ hrad x v) z, hlevi, hχ, map_smul]
  have hw : w ∈ Submodule.span (U 𝔤) (Set.range j) := by
    rw [compactLieInducedGenerator_span]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨v, rfl⟩
    exact hgen v
  · rw [smul_zero, smul_zero]
  · intro x y _ _ hx hy
    rw [smul_add, smul_add, hx, hy]
  · intro b x _ hx
    rw [← mul_smul, ← Subalgebra.mem_center_iff.mp z.property b, mul_smul, hx, smul_comm b]

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

private theorem oppositePairCharacter (T : Representations.{v} Q.leviPair)
    (χ : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter T.action χ) :
    HasInfinitesimalCharacter (Q.oppositeInducedPair T).action
      (χ.comp (ParabolicPBW.centralProjection Q)) :=
  Q.oppositeEnvelopingInduced_hasInfinitesimalCharacter T.action χ hχ

set_option maxHeartbeats 460000 in
/-- The normalized opposite induced algebraic joint module has ambient
infinitesimal-character parameter shifted by the nilradical half-sum. -/
theorem normalizedOppositeInduced_hasInfinitesimalCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) :
    HasInfinitesimalCharacter (Q.oppositeInducedPair (Q.normalizedLevi Z)).action
      (Q.C.centralCharacter (lam + Q.rhoU)) := by
  obtain ⟨χ, hχ, he⟩ := Q.exists_normalizedLevi_centralCharacter Z lam hZ
  have h := Q.oppositePairCharacter (Q.normalizedLevi Z) χ hχ
  rwa [he] at h

/-- Along the scalar half-trace deformation, normalized opposite induction
has ambient parameter `lam + (t + 1) • rhoU`. -/
theorem oppositeRhoDeformation_hasInfinitesimalCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) (t : ℂ) :
    HasInfinitesimalCharacter (RationalInduction.action Q.oppositeParabolic
      ((characterTwistAt Z.V (Q.leviDeterminantTwist Z.action) Q.leviRhoUCharacter t).comp
        Q.oppositeLeviProjection)) (Q.C.centralCharacter (lam + (t + 1) • Q.rhoU)) := by
  obtain ⟨ξ, hξ, hξg⟩ := Q.exists_leviRhoTwist_centralCharacter Z lam hZ (t + 2)
  have ht : t + 2 - 1 = t + 1 := by ring
  rw [ht] at hξg
  rw [Q.normalizedRhoTwist_eq_characterTwist, ← hξg]
  exact Q.oppositeEnvelopingInduced_hasInfinitesimalCharacter _ ξ hξ


end ClassicalFPP.ProperThetaStableParabolic
