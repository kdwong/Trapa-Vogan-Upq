import ClassicalFPP.OppositePrimitiveCentralExclusion
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.RationalComoduleExact

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{v} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "d" => Z.action.comp Q.oppositeLeviProjection
local notation "M" => compactLieInducedModule Q.oppositeParabolic d
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic d

/-- An irreducible inducing module gives irreducible opposite induction if
every nonzero enveloping submodule meets the inducing image. -/
theorem oppositeInducedPair_isIrreducible_of_intersection
    (hZ : Z.IsIrreducible)
    (hMeet : ∀ W : Submodule U M, W ≠ ⊥ → ∃ v : Z.V, v ≠ 0 ∧ j v ∈ W) :
    (Q.oppositeInducedPair Z).IsIrreducible := by
  let I := Q.oppositeInducedPair Z
  letI := Z.coaction
  letI := I.coaction
  change Nontrivial I.V ∧ ∀ S : TauCeti.Subcomodule ℂ B I.V,
    (∀ x m, m ∈ S → I.action x m ∈ S) → S = ⊥ ∨ S = ⊤
  have hj : Function.Injective (j) :=
    (show Function.LeftInverse (Q.comparisonCounit Z) (j) from Q.comparisonCounit_generator Z).injective
  let : Nontrivial Z.V := hZ.1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z.V
  refine ⟨nontrivial_of_ne (j x) (j y) (fun h ↦ hxy (hj h)), ?_⟩
  intro S hS
  by_cases hS₀ : S = ⊥
  · exact Or.inl hS₀
  right
  let W : Submodule U M :=
    { carrier := (S : Set I.V)
      zero_mem' := S.carrier.zero_mem
      add_mem' := S.carrier.add_mem
      smul_mem' := by
        intro u m hm
        induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing m with
        | «ι» x => exact hS x m hm
        | algebraMap c =>
          rw [IsScalarTower.algebraMap_smul]
          exact S.carrier.smul_mem c hm
        | add x y hx hy =>
          rw [add_smul]
          exact S.carrier.add_mem (hx hm) (hy hm)
        | mul x y hx hy =>
          rw [mul_smul]
          exact hx (hy hm) }
  have hW : W ≠ ⊥ := by
    obtain ⟨m, hm, hm₀⟩ := TauCeti.Subcomodule.ne_bot_iff.mp hS₀
    exact (Submodule.ne_bot_iff W).mpr ⟨m, hm, hm₀⟩
  obtain ⟨v, hv₀, hv⟩ := hMeet W hW
  let f : TauCeti.Comodule.Hom ℂ B Z.V I.V := ⟨j, by
    change _ = (Q.oppositeInducedPair Z).coact.comp j
    unfold Representations.coact
    rw [Q.oppositeInducedPair_coaction]
    exact Q.oppositeGenerator_rational Z⟩
  letI := RationalComodule.quotient S
  let R := RationalComodule.kernel ((RationalComodule.quotientMap S).comp f)
  have hR (u : Z.V) : u ∈ R ↔ j u ∈ S := by
    change S.carrier.mkQ (j u) = 0 ↔ j u ∈ S.carrier
    exact Submodule.Quotient.mk_eq_zero S.carrier
  have hstable (x : Q.l) (u : Z.V) (hu : u ∈ R) : Z.action x u ∈ R := by
    apply (hR _).mpr
    have he := compactLieInducedGenerator_intertwines Q.oppositeParabolic
      d (Q.leviInOpposite x) u
    change ι (x : 𝔤) • j u = j (Z.action (Q.oppositeLeviProjection (Q.leviInOpposite x)) u) at he
    rw [Q.oppositeLeviProjection_levi] at he
    rw [← he]
    exact hS (x : 𝔤) (j u) ((hR u).mp hu)
  have hR₀ : R ≠ ⊥ :=
    fun h ↦ hv₀ (TauCeti.Subcomodule.mem_bot.mp (h ▸ (hR v).mpr hv))
  have htop : R = ⊤ := (hZ.2 R hstable).resolve_left hR₀
  apply TauCeti.Subcomodule.toSubmodule_eq_top.mp
  have hgen : Submodule.span U (Set.range (j)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact (hR u).mp (htop ▸ TauCeti.Subcomodule.mem_top u)
  rw [compactLieInducedGenerator_span] at hgen
  have hM (m : M) : m ∈ W := hgen Submodule.mem_top
  exact top_unique (show (⊤ : Submodule ℂ I.V) ≤ S.toSubmodule from fun m _ ↦ hM m)

/-- Opposite induction from an irreducible algebraic Levi module on the weakly
good ray is irreducible when its coefficient includes the determinant shift. -/
theorem oppositeInducedPair_isIrreducible_of_weaklyGood
    (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hgood : InWeaklyGoodRange (Q.shiftedPairing lam)) (t : ℝ) (ht : 0 ≤ t)
    (hχ : Q.HasLeviInfinitesimalCharacter Z (lam + ((t : ℂ) + 2) • Q.rhoU)) :
    (Q.oppositeInducedPair Z).IsIrreducible := by
  obtain ⟨p, hp, hσ⟩ := hχ
  exact Q.oppositeInducedPair_isIrreducible_of_intersection Z hZ
    (Q.exists_inducingVector_in_oppositeInduced_submodule Z.action lam hgood t ht p hp hσ)

end ClassicalFPP.ProperThetaStableParabolic
