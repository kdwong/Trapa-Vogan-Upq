import ClassicalFPP.InducedSesquilinear
import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.ParabolicComparison

noncomputable section

open ModuleCat Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Evaluation

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private theorem coinducedApply_mul (p : LieSubalgebra ℂ g)
    (dp : p →ₗ⁅ℂ⁆ Module.End ℂ V) (f : envelopingCoinduced p dp) (a : U p) (u : U g) :
    f (inc p.incl a * u) = UniversalEnvelopingAlgebra.lift ℂ dp a (f u) := by
  let _ := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ dp).toRingHom
  exact (CoextendScalars.equiv (inc p.incl).toRingHom (ModuleCat.of (U p) V) f).map_smul a u

private theorem coinducedAct_apply (p : LieSubalgebra ℂ g)
    (dp : p →ₗ⁅ℂ⁆ Module.End ℂ V) (f : envelopingCoinduced p dp) (a u : U g) :
    (a • f : envelopingCoinduced p dp) u = f (u * a) := rfl

variable [Module (U g) W] [IsScalarTower ℂ (U g) W]

private def comparisonEvaluation (p : LieSubalgebra ℂ g) (dp : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : W →ₗ[U g] envelopingCoinduced p dp) : W →ₗ[ℂ] V where
  toFun x := F x (1 : U g)
  map_add' x y := by
    rw [map_add]
    rfl
  map_smul' c x := by
    have h := F.map_smul (algebraMap ℂ (U g) c) x
    rw [IsScalarTower.algebraMap_smul] at h
    change F (c • x) (1 : U g) = c • F x (1 : U g)
    rw [h, coinducedAct_apply, one_mul]
    have h₀ := coinducedApply_mul p dp (F x) (algebraMap ℂ (U p) c) 1
    rw [(inc p.incl).commutes, mul_one, (UniversalEnvelopingAlgebra.lift ℂ dp).commutes] at h₀
    exact h₀

end Evaluation

namespace ProperThetaStableParabolic

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type v} [AddCommGroup V] [Module ℂ V]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "adj" => complexEnvelopingAdjoint g₀
local notation "c₀" => complexificationConjugation g₀

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The comparison map gives the invariant sesquilinear pairing on
opposite-parabolic induction, with the prescribed PBW coefficients. -/
theorem exists_oppositeEnvelopingSesquilinear (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ (X : Q.l) v w, b (σ X v) w = b v (-σ (Q.leviConjugation X) w)) :
    let d := σ.comp Q.oppositeLeviProjection
    let I := compactLieInducedModule Q.oppositeParabolic d
    let j := compactLieInducedGenerator Q.oppositeParabolic d
    ∃ H : I →ₗ⋆[ℂ] I →ₗ[ℂ] ℂ,
      (∀ (v w : V) (u : U 𝔤),
        H (j v) (u • j w) = b v (UniversalEnvelopingAlgebra.lift ℂ σ (Q.envelopingProjection u) w)) ∧
      (∀ (u : U 𝔤) x y, H (u • x) y = H x (adj u • y)) := by
  dsimp only
  let d := σ.comp Q.oppositeLeviProjection
  let p := σ.comp Q.projection
  let I := compactLieInducedModule Q.oppositeParabolic d
  let j := compactLieInducedGenerator Q.oppositeParabolic d
  obtain ⟨F, hF, _⟩ := Q.existsUnique_oppositeEnvelopingComparison σ
  let e : I →ₗ[ℂ] V := comparisonEvaluation Q.q p F
  let ρ : U 𝔤 →ₐ[ℂ] Module.End ℂ I := Algebra.lsmul ℂ ℂ I
  let b' := b.compl₂ e
  have he (X : Q.oppositeParabolic) (w : I) :
      e (ρ (adj (ι (X : 𝔤))) w) =
        -σ (Q.leviConjugation (Q.oppositeLeviProjection X)) (e w) := by
    let Y : Q.q := ⟨c₀ (X : 𝔤), Q.conjugation_mem_parabolic X.property⟩
    have hY : Q.projection Y = Q.leviConjugation (Q.oppositeLeviProjection X) :=
      Q.projection_conjugation X
    change F (adj (ι (X : 𝔤)) • w) (1 : U 𝔤) = _
    rw [F.map_smul, complexEnvelopingAdjoint_ι, ← map_neg, coinducedAct_apply, one_mul]
    change F w (ι ((-Y : Q.q) : 𝔤)) = _
    have h := coinducedApply_mul Q.q p (F w) (ι (-Y : Q.q)) 1
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, mul_one,
      UniversalEnvelopingAlgebra.lift_ι_apply] at h
    change F w (ι ((-Y : Q.q) : 𝔤)) = p (-Y) (e w) at h
    have hn : p (-Y) = -σ (Q.leviConjugation (Q.oppositeLeviProjection X)) :=
      (map_neg p Y).trans (congrArg (fun Z : Q.l ↦ -σ Z) hY)
    exact h.trans (LinearMap.congr_fun hn (e w))
  have hbal (X : Q.oppositeParabolic) (v : V) (w : I) :
      b' (d X v) w = b' v (ρ (adj (ι (X : 𝔤))) w) := by
    change b (σ (Q.oppositeLeviProjection X) v) (e w) = b v (e (ρ (adj (ι (X : 𝔤))) w))
    rw [he, hb]
  obtain ⟨H, ⟨hgen, hadj⟩, _⟩ := existsUnique_induced_sesquilinear Q.oppositeParabolic d ρ b' hbal
  refine ⟨H, ?_, hadj⟩
  intro v w u
  change H (j v) (u • j w) = _
  rw [hgen]
  change b v (F (u • j w) (1 : U 𝔤)) = _
  rw [F.map_smul, coinducedAct_apply, one_mul, hF]

end ProperThetaStableParabolic
end ClassicalFPP
