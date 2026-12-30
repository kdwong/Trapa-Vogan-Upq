import ClassicalFPP.RationalCoinductionPartialEvaluation
import AlgebraicFPP.OrdinaryCartanCoinduction
import ClassicalFPP.SectionFourUnitaryMatrixCharacterTransport
import AlgebraicFPP.Symplectic.StandardCenter
import Upq.Aq.RelativeCenter
import Upq.Aq.Cyclic
import Upq.Aq.SpectrumUnique
import ClassicalFPP.RightCohomologicalSubquotientCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacterLieEquiv
import Upq.Aq.Section

/-! # Central characters and derived Zuckerman functors -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open Langlands.RealCoveringGroups CategoryTheory
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

section
/-! ## The central action on coinduction

The coextension of scalars argument of ClassicalFPP applies to
any split parabolic satisfying the relative congruence. -/

open ModuleCat LieAlgebra

namespace Central.Split

open private ClassicalFPP.RationalCoinduction.enveloping_lift_comp
  from ClassicalFPP.RationalCoinductionPartialEvaluation in
open private ClassicalFPP.OrdinaryInduction.envelopingCoinduction_lift_eq_lsmul
  from AlgebraicFPP.OrdinaryCartanCoinduction in
theorem coinduction {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {r l u m : LieSubalgebra ℂ g} (Q : Split r l u m)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (U g) →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Subalgebra.center ℂ (U g)) (v : V), lift σ (Q.π z.val) v = χ z • v) :
    HasInfinitesimalCharacter (EnvelopingCoinduction.action r (σ.comp Q.proj)) χ := by
  let d := σ.comp Q.proj
  let j := inc r.incl
  let e := inc (LieSubalgebra.inclusion Q.le)
  let : Module (U r) V := Module.compHom V (lift d).toRingHom
  let W := ModuleCat.of (U r) V
  let N : Set (U r) := Set.range fun x : u ↦ ι (LieSubalgebra.inclusion Q.sub x)
  have hn (n : U r) (hn : n ∈ N) (w : W) : n • w = 0 := by
    obtain ⟨x, rfl⟩ := hn
    change (lift d) (ι (LieSubalgebra.inclusion Q.sub x)) w = 0
    have hx : Q.proj (LieSubalgebra.inclusion Q.sub x) = 0 := Q.kill x
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, hx, map_zero, LinearMap.zero_apply]
  have he : (lift d).comp e = lift σ := by
    rw [← ClassicalFPP.RationalCoinduction.enveloping_lift_comp]
    exact congrArg (lift) (LieHom.ext fun x ↦ congrArg σ (Q.fix x))
  have hj : j.comp e = inc l.incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ Q.le
  intro z F
  let a := Q.centralProjection z
  have ha (w : W) : e a.val • w = algebraMap ℂ (U r) (χ z) • w := by
    change (lift d) (e a.val) w = (lift d) (algebraMap ℂ (U r) (χ z)) w
    rw [show (lift d) (e a.val) = (lift σ) a.val from DFunLike.congr_fun he a.val,
      (lift d).commutes]
    exact hχ z w
  have hz : (z : U g) - j (e a.val) ∈ Submodule.span ℂ {s : U g | ∃ n ∈ N,
      ∃ t : U g, s = j n * t} := by
    rw [show j (e a.val) = inc l.incl a.val from DFunLike.congr_fun hj a.val]
    refine (Submodule.span_mono ?_) (Q.central_projection_congruence z)
    rintro _ ⟨x, t, rfl⟩
    refine ⟨ι (LieSubalgebra.inclusion Q.sub x), ⟨x, rfl⟩, t, ?_⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    rfl
  rw [ClassicalFPP.OrdinaryInduction.envelopingCoinduction_lift_eq_lsmul]
  exact coextendScalars_central_scalar j W N hn z (e a.val) (χ z) ha hz F

end Central.Split

namespace Parabolic
variable (P : Parabolic G J) (Z : Representations.{0} P.pair)

theorem derived_character (χ : Subalgebra.center ℂ (U G.g) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter (P.N.normalizedCoinductionFunctor.obj Z).action χ) (j : ℕ) :
    HasInfinitesimalCharacter ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z).action χ :=
  Representations.zuckermanDerived_hasInfinitesimalCharacter P.N.compact G.algebraic.preservesBracket
    P.N.ambient_bracket G.coords.center_fixed _ χ hχ j

abbrev actual (G : UnitaryPair p q) (f : Fin (p+q) → ℤ) :=
  (Central.character f).comp (envelopingCenterMapOfLieEquiv G.coords.lie)

theorem spectrum_of_coinduced {X : Representations.{0} G.pair} {j : ℕ}
    (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z) (f : Fin (p+q) → ℤ)
    (hχ : HasInfinitesimalCharacter (P.N.normalizedCoinductionFunctor.obj Z).action (actual G f)) :
    Spectrum G X (List.ofFn f) := by
  have hc := (P.derived_character Z (actual G f) hχ j).comp_lieEquiv G.coords.lie.symm
  refine ⟨f,rfl,unitaryMatrixInfinitesimalCharacter_pairIso G.coords e.symm _ (Central.row_iff.mpr ?_)⟩
  intro z v
  refine (hc z v).trans ?_
  have he : envelopingCenterMapOfLieEquiv G.coords.lie
      (envelopingCenterMapOfLieEquiv G.coords.lie.symm z) = z := by
    apply Subtype.ext
    exact (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ G.coords.lie).apply_symm_apply z.val
  rw [AlgHom.comp_apply,actual,AlgHom.comp_apply,he]

end Parabolic
end

/-! ## The relative central projection of an ordered flag -/

namespace Parabolic
variable (P : Parabolic G J)

abbrev positive := P.layout.blocks G (· < ·) (fun h k ↦ lt_trans h k)

theorem positive_le : P.positive ≤ P.N.parabolic := by
  intro x hx
  exact (P.parabolic_entries _).mpr fun i j hij ↦ hx i j (not_lt.mpr hij.le)

theorem positive_zero (x : P.positive) :
    P.N.projection ⟨x.val,P.positive_le x.property⟩ = 0 := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (P.N.projection _).val = G.coords.lie 0
  rw [map_zero]
  ext i j
  rw [P.projection_entries]
  split
  next h => exact x.property i j (not_lt.mpr h.ge)
  rfl

def centralSplit : Central.Split P.N.parabolic P.levi P.positive P.opposite where
  compl := P.isCompl
  le := P.levi_le
  sub := P.positive_le
  proj := P.N.projection
  fix := P.project_into
  kill := P.positive_zero
  normal := P.normal
  mem := by
    refine Central.central_mem G.coords.lie (fun i ↦ -((P.layout.block i).val : ℝ)) ?_ ?_
    · intro x
      simp only [gt_iff_lt,neg_lt_neg_iff,Nat.cast_lt]
      rfl
    intro x
    simp only [neg_inj,Nat.cast_inj,Fin.val_inj]
    exact P.levi_entries x

/-- In every degree, the central action is that on the normalized Levi
module after composition with the relative projection. -/
theorem spectrum_of_levi (Z : Representations.{0} P.pair)
    {X : Representations.{0} G.pair} {j : ℕ}
    (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z) (f : Fin (p+q) → ℤ)
    (hχ : ∀ (z : Subalgebra.center ℂ (U G.g)) (v : Z.V),
      lift (P.normalized Z) (P.centralSplit.π z.val) v = actual G f z • v) :
    Spectrum G X (List.ofFn f) := by
  apply P.spectrum_of_coinduced Z e f
  apply RationalCoinduction.hasInfinitesimalCharacter_of_enveloping P.N.parabolic
    (P.N.normalizedInflationFunctor.obj Z) P.N.ambient_bracket
  have h : (P.N.normalizedInflationFunctor.obj Z).action =
      (P.normalized Z).comp P.centralSplit.proj :=
    LieHom.ext fun x ↦ LinearMap.ext fun v ↦ (P.normalized_project Z x v).symm
  rw [h]
  exact P.centralSplit.coinduction (P.normalized Z) _ hχ

end Parabolic

end Upq.Aq

end
