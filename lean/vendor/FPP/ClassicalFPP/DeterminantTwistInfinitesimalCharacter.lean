import ClassicalFPP.DeterminantUnitaryTwist
import ClassicalFPP.EnvelopingCharacterTranslation
import ClassicalFPP.ParabolicCartanProjection
import ClassicalFPP.ParabolicRhoShift

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Translation

variable {L H V : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing H] [LieAlgebra ℂ H]
  [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ (U L)

/-- Translation by a Lie character shifts the complete Cartan character,
retaining the defining positive-left projection congruence. -/
theorem characterTwist_infinitesimalCharacter
    (i : H →ₗ⁅ℂ⁆ L) (N : LieSubalgebra ℂ L)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : L →ₗ⁅ℂ⁆ ℂ) (t : ℂ)
    (hn : ∀ x : N, χ (x : L) = 0) (μ μ' : H →ₗ⁅ℂ⁆ ℂ)
    (hμ : ∀ x, μ' x = μ x + t * χ (i x))
    (p : Z →ₐ[ℂ] U H)
    (hp : ∀ z : Z, (z : U L) - TauCeti.UniversalEnvelopingAlgebra.map ℂ i (p z) ∈
      Submodule.span ℂ {u : U L | ∃ (x : N) (a : U L), u = ι ℂ (x : L) * a})
    (hs : HasInfinitesimalCharacter σ ((lift ℂ μ).comp p)) :
    ∃ p' : Z →ₐ[ℂ] U H,
      (∀ z : Z, (z : U L) - TauCeti.UniversalEnvelopingAlgebra.map ℂ i (p' z) ∈
        Submodule.span ℂ {u : U L | ∃ (x : N) (a : U L), u = ι ℂ (x : L) * a}) ∧
      HasInfinitesimalCharacter (characterTwistAt V σ χ t) ((lift ℂ μ').comp p') := by
  let Uᵢ := TauCeti.UniversalEnvelopingAlgebra.map ℂ i
  let Zₜ := characterTranslationCenter χ t
  let T := characterTranslation χ (-t)
  let Tₕ := characterTranslation (χ.comp i) (-t)
  let J := Submodule.span ℂ {u : U L | ∃ (x : N) (a : U L), u = ι ℂ (x : L) * a}
  have hJ {u : U L} (hu : u ∈ J) : T u ∈ J := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, a, rfl⟩
      apply Submodule.subset_span
      refine ⟨x, T a, ?_⟩
      simp only [T, map_mul, characterTranslation_ι, hn, mul_zero, map_zero, add_zero]
    · rw [map_zero]
      exact J.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact J.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact J.smul_mem c hx
  have hinv (z : Z) : T (Zₜ z).val = z.val := by
    change (characterTranslation χ (-t)).comp (characterTranslation χ t) z.val = z.val
    rw [characterTranslation_comp, neg_add_cancel, characterTranslation_zero, AlgHom.id_apply]
  have heval : (lift ℂ μ').comp Tₕ = lift ℂ μ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change lift ℂ μ' (Tₕ (ι ℂ x)) = lift ℂ μ (ι ℂ x)
    simp only [Tₕ, characterTranslation_ι, map_add, lift_ι_apply, AlgHom.commutes,
      LieHom.comp_apply, Algebra.algebraMap_self_apply, hμ, neg_mul, add_neg_cancel_right]
  refine ⟨Tₕ.comp (p.comp Zₜ), ?_, ?_⟩
  · intro z
    have hz := hJ (hp (Zₜ z))
    have hnat : T (Uᵢ (p (Zₜ z))) = Uᵢ (Tₕ (p (Zₜ z))) :=
      DFunLike.congr_fun (characterTranslation_natural χ (-t) i) _
    rw [map_sub, hinv, hnat] at hz
    exact hz
  · intro z v
    rw [lift_characterTwistAt]
    change (lift ℂ σ) (Zₜ z).val v = (lift ℂ μ') (Tₕ (p (Zₜ z))) • v
    rw [show (lift ℂ μ') (Tₕ (p (Zₜ z))) = (lift ℂ μ) (p (Zₜ z)) from
      DFunLike.congr_fun heval _]
    exact hs (Zₜ z) v

end Translation

namespace ProperThetaStableParabolic

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
private abbrev leviPositiveRootSubalgebra : LieSubalgebra ℂ Q.l :=
  (positiveRootSubalgebra Q.C.h Q.C.positiveElement).comap Q.l.incl

local notation "N" => leviPositiveRootSubalgebra Q
local notation "χ" => Q.leviRhoUCharacter

/-- Every Lie character of the actual Levi vanishes on its positive
root subalgebra. No vanishing hypothesis is required. -/
theorem leviCharacter_positiveRoot_eq_zero (η : Q.l →ₗ⁅ℂ⁆ ℂ) (x : N) :
    η (x : Q.l) = 0 := by
  let H := Q.C.positiveElement
  let adH := (LieAlgebra.ad ℂ 𝔤 (H : 𝔤)).comp Q.q.incl.toLinearMap
  have hrange : (positiveRootSubalgebra Q.C.h H).toSubmodule ≤ LinearMap.range adH := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    by_cases hspace : rootSpace Q.C.h (a : Q.C.h → ℂ) = ⊥
    · rw [hspace, LieSubmodule.bot_toSubmodule]
      exact bot_le
    have ha0 : a ≠ 0 := by
      intro he
      subst a
      simp at ha
    let w : Weight ℂ Q.C.h 𝔤 := ⟨a, hspace⟩
    have hw : w.IsNonZero := fun h ↦ ha0 (DFunLike.coe_injective h)
    let α : Q.C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
    have hg := Q.adapted α ((Q.C.rootBase_isPos_iff α).mpr ha)
    intro y hy
    let V (β : Q.C.h.root) : Submodule ℂ 𝔤 :=
      ⨆ (_ : 0 ≤ (β.1 Q.grading).re), (rootSpace Q.C.h (β.1 : Q.C.h → ℂ)).toSubmodule
    have hy' : y ∈ V α :=
      (le_iSup (fun _ : 0 ≤ (α.1 Q.grading).re ↦ (rootSpace Q.C.h (α.1 : Q.C.h → ℂ)).toSubmodule) hg) hy
    have hQ : (⨆ β, V β) ≤ Q.q.toSubmodule := by
      rw [Q.parabolic_space]
      exact le_sup_right
    have hyq : y ∈ Q.q := hQ ((le_iSup V α) hy')
    have hval : a H ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at ha
      exact lt_irrefl 0 ha
    refine ⟨(a H)⁻¹ • (⟨y, hyq⟩ : Q.q), ?_⟩
    change (LieAlgebra.ad ℂ 𝔤 (H : 𝔤)) ((a H)⁻¹ • y) = y
    rw [map_smul]
    change (a H)⁻¹ • ⁅(H : 𝔤), y⁆ = y
    have hlie : ⁅(H : 𝔤), y⁆ = a H • y :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hy H
    rw [hlie, smul_smul, inv_mul_cancel₀ hval, one_smul]
  have hx : ((x : Q.l) : 𝔤) ∈ (positiveRootSubalgebra Q.C.h H).toSubmodule := x.property
  obtain ⟨y, hy⟩ := hrange hx
  let j := LieSubalgebra.inclusion Q.levi_le_parabolic
  let Hq := j (LieSubalgebra.inclusion Q.cartan_le_levi H)
  have he : ⁅Hq, y⁆ = j (x : Q.l) := Subtype.ext hy
  let ψ := η.comp Q.projection
  have hz : ψ ⁅Hq, y⁆ = 0 := by rw [LieHom.map_lie, Ring.lie_def, mul_comm, sub_self]
  rw [he] at hz
  change η (Q.projection (j (x : Q.l))) = 0 at hz
  rwa [Q.projection_levis] at hz

private theorem leviRhoUCharacter_positiveRoot (x : N) : χ (x : Q.l) = 0 :=
  Q.leviCharacter_positiveRoot_eq_zero χ x

private def cartanEvaluation (mu : Module.Dual ℂ Q.C.h) : Q.C.h →ₗ⁅ℂ⁆ ℂ :=
  { mu with
    map_lie' := by
      intro x y
      change mu ⁅x, y⁆ = ⁅mu x, mu y⁆
      rw [LieModule.IsTrivial.trivial, map_zero, Ring.lie_def, mul_comm, sub_self] }

/-- Twisting by any scalar multiple of a Lie character shifts the full
Levi parameter by its actual Cartan restriction. The conclusion retains
an actual Harish--Chandra projection witness. -/
theorem exists_characterTwist_cartanCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) (η : Q.l →ₗ⁅ℂ⁆ ℂ) (t : ℂ) :
    ∃ p : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ Q.C.h,
      (∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l),
        (z : UniversalEnvelopingAlgebra ℂ Q.l) -
          TauCeti.UniversalEnvelopingAlgebra.map ℂ (LieSubalgebra.inclusion Q.cartan_le_levi) (p z) ∈
          Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ Q.l |
            ∃ (x : N) (w : UniversalEnvelopingAlgebra ℂ Q.l), u = ι ℂ (x : Q.l) * w}) ∧
      HasInfinitesimalCharacter (characterTwistAt Z.V Z.action η t)
        ((lift ℂ (Q.cartanEvaluation
          (lam + t • (η.toLinearMap.comp (LieSubalgebra.inclusion Q.cartan_le_levi).toLinearMap) +
            Q.rhoL))).comp p) := by
  obtain ⟨p, hp, hs⟩ := hZ
  let i := LieSubalgebra.inclusion Q.cartan_le_levi
  refine characterTwist_infinitesimalCharacter i N Z.action η t
    (Q.leviCharacter_positiveRoot_eq_zero η) _ _ (fun x ↦ ?_) p hp hs
  change (lam + t • (η.toLinearMap.comp i.toLinearMap) + Q.rhoL) x =
    (lam + Q.rhoL) x + t * η (i x)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LieHom.coe_toLinearMap, smul_eq_mul]
  ring

/-- A scalar half-trace twist has the shifted Levi character with its Cartan
projection witness, for an arbitrary complex parameter. -/
theorem exists_leviRhoTwist_cartanCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) (t : ℂ) :
    ∃ p : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ Q.C.h,
      (∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l),
        (z : UniversalEnvelopingAlgebra ℂ Q.l) -
          TauCeti.UniversalEnvelopingAlgebra.map ℂ (LieSubalgebra.inclusion Q.cartan_le_levi) (p z) ∈
          Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ Q.l |
            ∃ (x : N) (w : UniversalEnvelopingAlgebra ℂ Q.l), u = ι ℂ (x : Q.l) * w}) ∧
      HasInfinitesimalCharacter (characterTwistAt Z.V Z.action χ t)
        ((lift ℂ (Q.cartanEvaluation (lam + t • Q.rhoU + Q.rhoL))).comp p) := by
  obtain ⟨p, hp, hs⟩ := hZ
  let i := LieSubalgebra.inclusion Q.cartan_le_levi
  refine characterTwist_infinitesimalCharacter i N Z.action χ t
    Q.leviRhoUCharacter_positiveRoot _ _ (fun x ↦ ?_) p hp hs
  change (lam + t • Q.rhoU + Q.rhoL) x = (lam + Q.rhoL) x + t * χ (i x)
  rw [Q.leviRhoUCharacter_restrict]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  abel

/-- The nilradical determinant accounts for two half-trace shifts. -/
theorem normalizedRhoTwist_eq_characterTwist {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (t : ℂ) :
    characterTwistAt V (Q.leviDeterminantTwist σ) χ t = characterTwistAt V σ χ (t + 2) := by
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  rw [characterTwistAt_apply, Q.leviDeterminantTwist_apply, characterTwistAt_apply]
  have hχ : (2 : ℂ) * χ x = Q.determinantTrace x := by
    change (2 : ℂ) * ((1 / 2 : ℂ) * Q.determinantTrace x) = Q.determinantTrace x
    ring
  change σ x v + Q.determinantTrace x • v + (t * χ x) • v =
    σ x v + ((t + 2) * χ x) • v
  rw [← hχ, add_mul, add_smul]
  abel

/-- The determinant power shifts the Levi infinitesimal character by twice
the exponent times the half-sum of the nilradical roots. -/
theorem determinantPowerLevi_hasLeviInfinitesimalCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h) (n : ℕ)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Q.HasLeviInfinitesimalCharacter (Q.determinantPowerLevi Z n)
      (lam + (2 * (n : ℂ)) • Q.rhoU) :=
  Q.exists_leviRhoTwist_cartanCharacter Z lam hZ (2 * (n : ℂ))

/-- The character of the twisted Levi Lie action pulls back along the relative
central projection to the corresponding ambient parameter. -/
theorem exists_leviRhoTwist_centralCharacter
    (Z : Representations.{v} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) (t : ℂ) :
    ∃ ξ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l) →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacter (characterTwistAt Z.V Z.action χ t) ξ ∧
      ξ.comp (ParabolicPBW.centralProjection Q) =
        Q.C.centralCharacter (lam + (t - 1) • Q.rhoU) := by
  obtain ⟨p, hp, hs⟩ := Q.exists_leviRhoTwist_cartanCharacter Z lam hZ t
  refine ⟨_, hs, ?_⟩
  rw [AlgHom.comp_assoc, Q.leviCartanProjection_comp_centralProjection p hp]
  have he : lam + t • Q.rhoU + Q.rhoL = (lam + (t - 1) • Q.rhoU) + Q.C.rho := by
    rw [Q.rho_eq_rhoL_add_rhoU, sub_smul, one_smul]
    abel
  rw [he]
  rfl


end ProperThetaStableParabolic
end ClassicalFPP
