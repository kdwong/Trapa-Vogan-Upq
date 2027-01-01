import Upq.Aq.FactorInclusion
import Upq.Aq.OuterCharacter
import Upq.Aq.TensorLength
import Upq.Aq.SpectrumUnique

/-! # The infinitesimal character of a finite length product and its subquotients -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory Function
open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks.Factors
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {F : Factors P} {Y : F.Modules} {Λ : F.Characters} {Z W : Representations.{0} P.pair}

def HasCharacter (F : Factors P) (Z : Representations.{0} P.pair) (Λ : F.Characters) :=
  ∀ i, HasInfinitesimalCharacter (F.action i Z)
    (matrixShiftedCartanCharacter _ (lowerCartanProjection _) (fun j ↦ (Λ i j : ℂ)))

private theorem central_map (f : Z ⟶ W) (i) :
    ∀ u v, linearMap f (lift ℂ (F.action i Z) u v) =
      lift ℂ (F.action i W) u (linearMap f v) :=
  SectionThree.intertwines_enveloping_lift _ _ (linearMap f)
    (fun x ↦ (morphism_intertwines f).1 ((F.lieInclusion i) ((F.K i).coords.lie.symm x)))

theorem HasCharacter.subquotient (hw : F.HasCharacter W Λ) (hz : Z.IsSubquotient W) :
    F.HasCharacter Z Λ := by
  obtain ⟨M,f,g,hf,hg⟩ := hz
  intro i
  exact ((hw i).of_injective _ hf (central_map (F := F) f i)).of_surjective _ hg
    (central_map (F := F) g i)

private theorem partial_action (i) (L : (Y i).V →ₗ[ℂ] W.V)
    (hl : ∀ a v, L (F.small Y i a v) = F.large W i a (L v))
    (x : UnitaryMatrixLie (F.r i) (F.s i)) (v : (Y i).V) :
    L ((F.K i).coords.matrixAction (Y i) x v) = F.action i W x (L v) := by
  change L ((Y i).action ((F.K i).coords.lie.symm x) v) =
    W.action (F.insertBlock i ((F.K i).coords.lie.symm x)) (L v)
  rw [(F.K i).coords.generator_expansion ((F.K i).coords.lie.symm x)]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,insert_unit]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    congrArg (_ • ·) (hl (a,b) v)

/-- The center of the i-th enveloping algebra acts on a pure tensor
through its action on the i-th entry. -/
theorem Product.character (hw : F.Product Y W)
    (h : ∀ i, (F.K i).coords.HasMatrixInfinitesimalCharacter (Y i) (Λ i)) :
    F.HasCharacter W Λ := by
  obtain ⟨e,he⟩ := hw
  intro i z w
  obtain ⟨x,rfl⟩ := e.surjective w
  induction x using PiTensorProduct.induction_on with
  | add u v hu hv => rw [map_add,map_add,hu,hv,smul_add]
  | smul_tprod c v =>
    let L := (e.toLinearMap.compMultilinearMap (PiTensorProduct.tprod ℂ)).toLinearMap v i
    have hl (a) (u : (Y i).V) : L (F.small Y i a u) = F.large W i a (L u) := by
      simpa only [update_self,update_idem] using! he i (update v i u) a
    have hv : e (PiTensorProduct.tprod ℂ v) = L (v i) := by
      change _ = e (PiTensorProduct.tprod ℂ (update v i (v i)))
      rw [update_eq_self]
    have hc := unitaryMatrixInfinitesimalCharacter_projection (F.K i).coords (Y i) (Λ i) _
      (lowerCartanProjection_spec _) (h i)
    rw [map_smul,map_smul,hv,← SectionThree.intertwines_enveloping_lift _ _ L
      (partial_action i L hl),hc z,map_smul,smul_comm]
    rfl

/-- For a product Levi, weak goodness is the set of inequalities
on pairs of coordinates belonging to distinct factors. -/
def WeaklyGood (F : Factors P) (Z : Representations.{0} P.pair) : Prop :=
  Operators.FiniteLength (F.generators Z) ∧ ∃ Λ, F.HasCharacter Z Λ ∧
    ∀ i j, i < j → ∀ a b, Λ j b + Vogan.Data.outer I j ≤ Λ i a + Vogan.Data.outer I i

theorem WeaklyGood.subquotient (hw : F.WeaklyGood W) (hz : Z.IsSubquotient W) :
    F.WeaklyGood Z := by
  obtain ⟨h,Λ,hΛ,he⟩ := hw
  refine ⟨?_,Λ,hΛ.subquotient hz,he⟩
  obtain ⟨M,f,g,hf,hg⟩ := hz
  exact (h.pull (generator_map f) hf).push (generator_map g) hg

end Upq.Aq.Blocks.Factors
end
