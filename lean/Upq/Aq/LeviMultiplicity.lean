import Upq.FactorEvaluation
import Upq.GeneralCompact
import Upq.Aq.RecognizeLine
import Upq.Aq.LeviFactors

/-! # A simple module for one factor and its multiplicity space -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Submodule
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q r s : ℕ} {G : UnitaryPair p q} {K : UnitaryPair r s}
  {I : Columns} {P : Parabolic G I} {Z : Representations.{0} P.pair}
  {k : Fin I.length} {T : Representations.{0} K.pair}
  (u : Nest.Within P.layout k r s)

namespace Multiplicity

local notation "Site" => Fin (r+s) × Fin (r+s)

abbrev small (K : UnitaryPair r s) (T : Representations.{0} K.pair) (ij : Site) :=
  T.action (K.coords.generatorUnit ij.1 ij.2)

abbrev large (Z : Representations.{0} P.pair) (ij : Site) :=
  Z.action (P.unitAt ((u.member ij.1).trans (u.member ij.2).symm))

abbrev space (K : UnitaryPair r s) (T : Representations.{0} K.pair)
    (Z : Representations.{0} P.pair) :=
  BalancedTensor.intertwiners (small K T) (large u Z)

def evaluation (K : UnitaryPair r s) (T : Representations.{0} K.pair)
    (Z : Representations.{0} P.pair) : T.V ⊗[ℂ] space u K T Z →ₗ[ℂ] Z.V :=
  TensorProduct.lift (space u K T Z).subtype.flip

theorem simple (hi : T.IsIrreducible) (S : Submodule ℂ T.V)
    (hS : ∀ i x, x ∈ S → small K T i x ∈ S) (hn : S ≠ ⊥) : S = ⊤ := by
  refine (CompactProduct.stable_dichotomy K hi S ?_).resolve_left hn
  intro X v hv
  rw [K.coords.generator_expansion X]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.smul_mem _ (hS (i,j) v hv)

theorem faithful (hc : T.IsHarishChandra) (hi : T.IsIrreducible)
    {μ : Dominant r s} (hμ : K.Occurs T μ) :
    Function.Injective (evaluation u K T Z) := by
  have := hi.1
  let := K.finite_space T hc μ
  let := Submodule.finiteDimensional_of_le (K.hw_le T hc μ)
  obtain ⟨x,hx,hn⟩ := (K.occurs_iff_highest T hc μ).mp hμ
  refine FactorEvaluation.injective (small K T) (large u Z) (simple hi)
    (K.hw T μ) (by intro h; rw [h] at hx; exact hn hx) ?_
    (space u K T Z).subtype.flip (fun i v f ↦ f.property i v) ?_
  · intro f hf
    have h : Compact.Intertwines (K.units T) (K.units T) f :=
      fun ij v ↦ hf (finSumFinEquiv ij.val.1,finSumFinEquiv ij.val.2) v
    exact fun _ hv ↦ h.map_highest hv
  exact fun f hf ↦ Subtype.ext (LinearMap.ext hf)

end Multiplicity

end Upq.Aq.Blocks
end
