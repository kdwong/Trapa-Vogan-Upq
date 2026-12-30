import ClassicalFPP.ParabolicHermitian
import ClassicalFPP.EnvelopingAdjunction
import ClassicalFPP.HermitianDual

noncomputable section

open Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "adj" => complexEnvelopingAdjoint g₀
local notation "c₀" => complexificationConjugation g₀
local notation "d" => σ.comp Q.oppositeLeviProjection
local notation "Ind" => compactLieInducedModule Q.oppositeParabolic d
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic d

private theorem leviConjugation_lie (x y : Q.l) :
    Q.leviConjugation ⁅x, y⁆ = ⁅Q.leviConjugation x, Q.leviConjugation y⁆ :=
  Subtype.ext ((c₀).map_lie (x : 𝔤) (y : 𝔤))

/-- The conjugate-linear dual of the Levi representation, inflated to the parabolic. -/
abbrev parabolicHermitianDualAction : Q.q →ₗ⁅ℂ⁆ Module.End ℂ (FullHermitianDual V) :=
  (fullHermitianDualAction σ Q.leviConjugation (leviConjugation_lie Q)).comp Q.projection

local notation "dDual" => Q.parabolicHermitianDualAction σ
local notation "Coind" => envelopingCoinduced Q.q dDual
local notation "evalCoind" => EnvelopingCoinduction.counit Q.q dDual
local notation "aDualU" => envelopingHermitianDualAction (g₀ := g₀) (Algebra.lsmul ℂ ℂ Ind)
local notation "aDual" => LieHom.comp (AlgHom.toLieHom (aDualU)) ι

private def restrictDual : FullHermitianDual Ind →ₗ[ℂ] FullHermitianDual V where
  toFun f := f.comp j
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

private theorem oppositeProjection_conjugate (X : Q.q) :
    Q.oppositeLeviProjection ⟨c₀ (X : 𝔤), Q.conjugation_mem_oppositeParabolic X.property⟩ =
      Q.leviConjugation (Q.projection X) := by
  let Y : Q.oppositeParabolic := ⟨c₀ (X : 𝔤), Q.conjugation_mem_oppositeParabolic X.property⟩
  have e := Q.projection_conjugation Y
  have he : (⟨c₀ (Y : 𝔤), Q.conjugation_mem_parabolic Y.property⟩ : Q.q) = X :=
    Subtype.ext (complexificationConjugation_involutive g₀ _)
  rw [he] at e
  change Q.oppositeLeviProjection Y = Q.leviConjugation (Q.projection X)
  rw [e, Q.leviConjugation_involutive]

private theorem restrictDual_intertwines (X : Q.q) (f : FullHermitianDual Ind) :
    restrictDual Q σ (aDual (X : 𝔤) f) = dDual X (restrictDual Q σ f) := by
  apply LinearMap.ext
  intro v
  let Y : Q.oppositeParabolic := ⟨c₀ (X : 𝔤), Q.conjugation_mem_oppositeParabolic X.property⟩
  change f (adj (ι (X : 𝔤)) • j v) = (dDual X (restrictDual Q σ f)) v
  rw [complexEnvelopingAdjoint_ι, neg_smul, map_neg]
  change -f (ι (Y : 𝔤) • j v) = -f (j (σ (Q.leviConjugation (Q.projection X)) v))
  rw [compactLieInducedGenerator_intertwines, LieHom.comp_apply, Q.oppositeProjection_conjugate X]

private abbrev comparison : FullHermitianDual Ind →ₗ[ℂ] Coind :=
  EnvelopingCoinduction.lift Q.q dDual aDual (restrictDual Q σ) (restrictDual_intertwines Q σ)

private theorem comparison_apply (f : FullHermitianDual Ind) (u : U 𝔤) (v : V) :
    comparison Q σ f u v = f (adj u • j v) := by
  have h : ρ aDual = aDualU := by
    symm
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
    rfl
  calc
    _ = restrictDual Q σ (ρ aDual u f) v :=
      congrArg (fun z : FullHermitianDual V ↦ z v)
        (EnvelopingCoinduction.lift_apply Q.q dDual aDual (restrictDual Q σ)
          (restrictDual_intertwines Q σ) f u)
    _ = _ := by rw [h]; rfl

private theorem comparison_injective : Function.Injective (comparison Q σ) := by
  intro f f' hh
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span (U 𝔤) (Set.range j) := by
    rw [compactLieInducedGenerator_span]
    trivial
  suffices ∀ u : U 𝔤, f (u • x) = f' (u • x) from by simpa only [one_smul] using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    intro u
    have h := congrArg (fun F : Coind ↦ F (adj u) v) hh
    have e := comparison_apply Q σ f (adj u) v
    have e' := comparison_apply Q σ f' (adj u) v
    rw [complexEnvelopingAdjoint_involutive] at e e'
    exact e.symm.trans (h.trans e')
  | zero => simp
  | add x y _ _ hx hy => intro u; simp only [smul_add, map_add, hx, hy]
  | smul t x _ hx => intro u; rw [← mul_smul]; exact hx (u * t)

private def generatorPairing : V →ₗ⋆[ℂ] Coind →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v F ↦ evalCoind F v)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

private theorem generatorPairing_balanced (X : Q.oppositeParabolic) (v : V) (F : Coind) :
    generatorPairing Q σ (d X v) F =
      generatorPairing Q σ v (adj (ι (X : 𝔤)) • F) := by
  let Y : Q.q := ⟨c₀ (X : 𝔤), Q.conjugation_mem_parabolic X.property⟩
  change (evalCoind F) (σ (Q.oppositeLeviProjection X) v) =
    (evalCoind (adj (ι (X : 𝔤)) • F)) v
  rw [complexEnvelopingAdjoint_ι, neg_smul, map_neg, LinearMap.neg_apply]
  change (evalCoind F) (σ (Q.oppositeLeviProjection X) v) =
    -(evalCoind (EnvelopingCoinduction.action Q.q dDual (Y : 𝔤) F)) v
  rw [EnvelopingCoinduction.counit_intertwines]
  change (evalCoind F) (σ (Q.oppositeLeviProjection X) v) =
    -(-(evalCoind F) (σ (Q.leviConjugation (Q.projection Y)) v))
  rw [show Q.projection Y = Q.leviConjugation (Q.oppositeLeviProjection X) from Q.projection_conjugation X,
    Q.leviConjugation_involutive, neg_neg]

private theorem comparison_surjective : Function.Surjective (comparison Q σ) := by
  obtain ⟨H, ⟨hgen, hadj⟩, _⟩ := existsUnique_induced_sesquilinear Q.oppositeParabolic d
    (Algebra.lsmul ℂ ℂ Coind) (generatorPairing Q σ) (generatorPairing_balanced Q σ)
  intro F
  refine ⟨H.flip F, ?_⟩
  let _ := Module.compHom (FullHermitianDual V) (ρ dDual).toRingHom
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change U 𝔤 at u
  apply LinearMap.ext
  intro v
  change comparison Q σ (H.flip F) u v = F u v
  calc
    _ = H (adj u • j v) F := comparison_apply Q σ (H.flip F) u v
    _ = _ := by
      rw [hadj, complexEnvelopingAdjoint_involutive, hgen]
      change (evalCoind (u • F)) v = F u v
      exact congrArg (fun z : U 𝔤 ↦ F z v) (one_mul u)

/-- The full algebraic Hermitian dual of opposite enveloping induction is enveloping
coinduction of the Hermitian dual of the Levi coefficient. -/
def oppositeEnvelopingHermitianDualEquiv : FullHermitianDual Ind ≃ₗ[ℂ] Coind :=
  LinearEquiv.ofBijective (comparison Q σ) ⟨comparison_injective Q σ, comparison_surjective Q σ⟩

theorem oppositeEnvelopingHermitianDualEquiv_apply
    (f : FullHermitianDual Ind) (u : U 𝔤) (v : V) :
    Q.oppositeEnvelopingHermitianDualEquiv σ f u v = f (adj u • j v) :=
  comparison_apply Q σ f u v

theorem oppositeEnvelopingHermitianDualEquiv_intertwines (x : 𝔤) (f : FullHermitianDual Ind) :
    Q.oppositeEnvelopingHermitianDualEquiv σ (aDual x f) =
      EnvelopingCoinduction.action Q.q dDual x (Q.oppositeEnvelopingHermitianDualEquiv σ f) :=
  EnvelopingCoinduction.lift_intertwines Q.q dDual aDual (restrictDual Q σ)
    (restrictDual_intertwines Q σ) x f

/-- Under Hermitian duality the invariant form has the prescribed coinduced
Poincaré--Birkhoff--Witt coefficients on the inducing vectors. -/
theorem oppositeEnvelopingHermitianDualEquiv_form_generator
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H : Ind →ₗ⋆[ℂ] Ind →ₗ[ℂ] ℂ)
    (hcoeff : ∀ (v w : V) (u : U 𝔤), H (j v) (u • j w) = b v (ρ σ (Q.envelopingProjection u) w))
    (hAdj : ∀ (u : U 𝔤) x y, H (u • x) y = H x (adj u • y))
    (v w : V) (u : U 𝔤) :
    Q.oppositeEnvelopingHermitianDualEquiv σ (hermitianDualMap H (j w)) u v =
      b v (ρ σ (Q.envelopingProjection u) w) := by
  calc
    _ = H (adj u • j v) (j w) :=
      Q.oppositeEnvelopingHermitianDualEquiv_apply σ _ u v
    _ = _ := by
      rw [hAdj, complexEnvelopingAdjoint_involutive, hcoeff]

end ClassicalFPP.ProperThetaStableParabolic
