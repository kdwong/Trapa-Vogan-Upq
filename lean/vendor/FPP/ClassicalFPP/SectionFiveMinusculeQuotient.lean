import ClassicalFPP.SectionFiveMinusculeRoots
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-! The cyclic positive-root quotient and its defining weight-vector maps.
Its identification with the dual of an irreducible highest-weight module
is not assumed or asserted. -/

noncomputable section

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem cyclic_quotient_map_iff {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (S : Set A) (v : M) :
    (∃! f : (A ⧸ Submodule.span A S) →ₗ[A] M,
      f ((Submodule.span A S).mkQ 1) = v) ↔ ∀ a ∈ S, a • v = 0 := by
  let N := Submodule.span A S
  constructor
  · rintro ⟨f, hf, _⟩ a ha
    have he : f (N.mkQ a) = a • v := by
      calc
        f (N.mkQ a) = f (a • N.mkQ 1) := by rw [← N.mkQ.map_smul]; simp
        _ = a • v := by rw [f.map_smul, hf]
    rw [← he, show N.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero N).mpr
      (Submodule.subset_span ha), map_zero]
  · intro h
    let F := LinearMap.toSpanSingleton A M v
    have hN : N ≤ F.ker := Submodule.span_le.mpr h
    refine ⟨N.liftQ F hN, by simp [Submodule.liftQ_apply, F], ?_⟩
    intro g hg
    apply (LinearMap.cancel_right N.mkQ_surjective).mp
    rw [Submodule.liftQ_mkQ]
    exact LinearMap.ext_ring (by simpa [F] using hg)

theorem exists_cyclic_quotient_surjection {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (S : Set A) (v : M) (hS : ∀ a ∈ S, a • v = 0) (hgen : Submodule.span A {v} = ⊤) :
    ∃ f : (A ⧸ Submodule.span A S) →ₗ[A] M,
      f ((Submodule.span A S).mkQ 1) = v ∧ Function.Surjective f := by
  obtain ⟨f, hf, _⟩ := (cyclic_quotient_map_iff S v).mpr hS
  have hle : Submodule.span A {v} ≤ f.range :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_, hf⟩)
  exact ⟨f, hf, LinearMap.range_eq_top.mp (top_unique (hgen ▸ hle))⟩

variable (n : ℕ)
local notation "V" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

def minusculeSimpleSymplecticRoot : Fin n ⊕ Unit → LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ :=
  Sum.elim (fun a ↦ minusculeDifferenceRoot a.castSucc a.succ)
    (fun _ ↦ minusculeLongRoot (Fin.last n))

def minusculeSimpleOperator : Fin n ⊕ Unit → Module.End ℂ V :=
  Sum.elim (fun a ↦ (minusculeDifferenceRoot a.castSucc a.succ).val.toLin')
    (fun _ ↦ (minusculeLongRoot (Fin.last n)).val.toLin')

def minusculePositiveAlgebra : LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) :=
  LieSubalgebra.lieSpan ℂ _ (Set.range (minusculeSimpleSymplecticRoot n))

def minusculePositiveRoot (a : Fin n ⊕ Unit) : minusculePositiveAlgebra n :=
  ⟨minusculeSimpleSymplecticRoot n a, LieSubalgebra.subset_lieSpan (Set.mem_range_self a)⟩

local notation "U" => UniversalEnvelopingAlgebra ℂ (minusculePositiveAlgebra n)

def minusculePositiveAction : U →ₐ[ℂ] Module.End ℂ V :=
  UniversalEnvelopingAlgebra.lift ℂ
    (minusculeDefiningLieHom.comp (minusculePositiveAlgebra n).incl)

instance minusculePositiveModule : Module U V :=
  Module.compHom V (minusculePositiveAction n).toRingHom

def minusculeRootExponent (μ : Weight (n + 1)) : Fin n ⊕ Unit → ℕ :=
  Sum.elim (fun a ↦ μ a.castSucc - μ a.succ + 1) (fun _ ↦ μ (Fin.last n) + 1)

def minusculePositiveRelation (μ : Weight (n + 1)) (a : Fin n ⊕ Unit) : U :=
  UniversalEnvelopingAlgebra.ι ℂ (minusculePositiveRoot n a) ^ minusculeRootExponent n μ a

def minusculePositiveRelations (μ : Weight (n + 1)) : Submodule U U :=
  Submodule.span U (Set.range (minusculePositiveRelation n μ))

theorem minusculePositiveRelation_smul (μ : Weight (n + 1)) (a : Fin n ⊕ Unit) (v : V) :
    minusculePositiveRelation n μ a • v =
      (minusculeSimpleOperator n a ^ minusculeRootExponent n μ a) v := by
  change minusculePositiveAction n (minusculePositiveRelation n μ a) v = _
  simp only [minusculePositiveRelation, minusculePositiveAction, map_pow,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  cases a <;> rfl

/-- A defining weight vector is the image of the cyclic generator exactly
when its shift of the dominant weight is dominant. -/
theorem minuscule_positive_quotient_map_iff (μ : Weight (n + 1)) (hμ : Antitone μ)
    (s : Fin (n + 1) ⊕ Fin (n + 1)) :
    (∃! f : (U ⧸ minusculePositiveRelations n μ) →ₗ[U] V,
      f ((minusculePositiveRelations n μ).mkQ 1) = Pi.single s 1) ↔
      Antitone (minusculeShift μ s) ∧ ∀ j, 0 ≤ minusculeShift μ s j := by
  rw [minusculePositiveRelations, cyclic_quotient_map_iff, ← minuscule_simple_root_powers_iff μ hμ s]
  simp only [Set.forall_mem_range, minusculePositiveRelation_smul, Sum.forall,
    minusculeSimpleOperator, minusculeRootExponent, MinusculeRootPowers]
  simp

/-- The content-one wall test supplies a nonzero quotient map for every
dominant directional lowering above that wall. -/
theorem lowering_minuscule_quotient_map_above_one {q : ℕ} (α : Weight (n + 1)) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β) (i : Fin (n + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    ∃ f : (U ⧸ minusculePositiveRelations n α) →ₗ[U] V,
      f ((minusculePositiveRelations n α).mkQ 1) = Pi.single (Sum.inr i) 1 ∧ f ≠ 0 := by
  have he : minusculeShift α (Sum.inr i) = fun j ↦ (α j : ℤ) - if j = i then 1 else 0 := by
    funext j
    by_cases hj : j = i <;> simp [minusculeShift, hj, sub_eq_add_neg]
  obtain ⟨f, hf, _⟩ := (minuscule_positive_quotient_map_iff n α hα (Sum.inr i)).mpr
    (by rw [he]; exact ⟨hshift, lowering_nonnegative_above_one hα hβ i hshift hc⟩)
  refine ⟨f, hf, fun hz ↦ minuscule_basis_ne_zero (Sum.inr i) ?_⟩
  rw [← hf, hz]
  rfl

/-- A surjective positive-root presentation supplies the cyclic vector
required by the tensor highest-weight argument. -/
theorem minuscule_positive_presentation_cyclic (μ : Weight (n + 1))
    {N : Type*} [AddCommGroup N] [Module ℂ N] [Module U N] [IsScalarTower ℂ U N]
    [LieRingModule (minusculePositiveAlgebra n) N] [LieModule ℂ (minusculePositiveAlgebra n) N]
    (f : (U ⧸ minusculePositiveRelations n μ) →ₗ[U] N) (hf : Function.Surjective f)
    (hcompat : ∀ (X : minusculePositiveAlgebra n) (v : N),
      (UniversalEnvelopingAlgebra.ι ℂ X : U) • v = ⁅X, v⁆) :
    LieSubmodule.lieSpan ℂ (minusculePositiveAlgebra n)
      {f ((minusculePositiveRelations n μ).mkQ 1)} = ⊤ := by
  apply (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hcompat).injective
  rw [TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan, map_top]
  apply top_unique
  intro v _
  obtain ⟨q, rfl⟩ := hf v
  obtain ⟨u, rfl⟩ := (minusculePositiveRelations n μ).mkQ_surjective q
  have h := (Submodule.span U {f ((minusculePositiveRelations n μ).mkQ 1)}).smul_mem u
    (Submodule.subset_span (Set.mem_singleton _))
  simpa only [← f.map_smul, ← (minusculePositiveRelations n μ).mkQ.map_smul,
    smul_eq_mul, mul_one] using h

end ClassicalFPP.SectionFive
