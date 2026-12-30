import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.SelectedConstituentCommonSource
import Upq.Aq.Arrays
import Upq.Aq.Cyclic
import Upq.SimpleQuotient

/-! # Classes of finite length representations -/
noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y Z : Representations.{0} G.pair}
  {I J : Columns} {A B : Virtual G} {L E : Multiset ℤ} {U V : SimpleObject G}

open Representations

/-- A composition series with its multiplicities. Each arrow is a morphism
of the algebraic pair. Exactness is tested on the underlying vector spaces. -/
inductive Series (G : UnitaryPair p q) : Representations.{0} G.pair → Virtual G → Prop
  | nil {X : Representations.{0} G.pair} : Subsingleton X.V → Series G X 0
  | cons {X Y : Representations.{0} G.pair} {A : Virtual G} (U : SimpleObject G)
      (i : Y ⟶ X) (f : X ⟶ U.val)
      (ha : Function.Injective (linearMap i)) (hb : Function.Surjective (linearMap f))
      (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
      (h : Series G Y A) : Series G X (A + singletonClass G U)

namespace Series

theorem nonneg (h : Series G X A) : 0 ≤ A := by
  induction h with
  | nil => exact le_rfl
  | cons U _ _ _ _ _ _ ih =>
    exact add_nonneg ih (Finsupp.single_nonneg.mpr (by decide))

theorem trivial (h : Series G X A) (hx : Subsingleton X.V) : A = 0 := by
  cases h with
  | nil => rfl
  | cons U _ _ _ hb =>
    exact False.elim (not_nontrivial_iff_subsingleton.mpr (Function.Surjective.subsingleton hb)
      U.property.2.1)

theorem equal (f : U.val ⟶ V.val) (hn : f ≠ 0) : singletonClass G U = singletonClass G V := by
  have he : (Quot.mk _ U : Class G) = Quot.mk _ V :=
    Quot.sound ⟨SectionThree.irreduciblePairComparisonIso U.property.2 V.property.2 f hn⟩
  rw [singletonClass,singletonClass,he]

theorem quotient_le (h : Series G X A) (g : X ⟶ V.val) (hn : g ≠ 0) :
    singletonClass G V ≤ A := by
  induction h with
  | nil hx =>
    exact False.elim (hn (hom_ext (LinearMap.ext fun x ↦ by
      rw [hx.elim x 0, map_zero, map_zero])))
  | @cons X Y B U i f ha hb he ht ih =>
    by_cases hk : i ≫ g = 0
    · obtain ⟨a, ha⟩ := exists_factor_of_kernel_le f hb g (by
        rw [← he, LinearMap.range_le_ker_iff, ← linearMap_comp, hk, linearMap_zero])
      have hne : a ≠ 0 := fun e ↦ hn (ha.symm.trans (by simp [e]))
      rw [equal (U := U) (V := V) a hne]
      exact le_add_of_nonneg_left ht.nonneg
    exact le_trans (ih (i ≫ g) hk)
      (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (by decide)))

theorem quotient (h : Series G X A) (D : G.SimpleQuotient X) :
    singletonClass G ⟨D.Y,D.hc,D.simple⟩ ≤ A := by
  have := D.simple.1
  exact h.quotient_le D.projection (fun e ↦ LinearMap.ne_zero_of_surjective D.onto (congrArg linearMap e))

theorem simple (h : Series G X A) (hc : X.IsHarishChandra) (hi : X.IsIrreducible) :
    A = singletonClass G ⟨X,hc,hi⟩ := by
  cases h with
  | nil hx => exact False.elim (not_nontrivial_iff_subsingleton.mpr hx hi.1)
  | @cons _ Y B U i f ha hb he ht =>
    have := U.property.2.1
    have hn : f ≠ 0 := fun e ↦ LinearMap.ne_zero_of_surjective hb (congrArg linearMap e)
    have ho : Subsingleton Y.V := by
      rw [LinearMap.ker_eq_bot.mpr (hi.injective f hn),LinearMap.range_eq_bot] at he
      exact ⟨fun y z ↦ ha (by rw [he]; rfl)⟩
    rw [ht.trivial ho,zero_add]
    exact (equal (U := ⟨X,hc,hi⟩) (V := U) f hn).symm

end Series

theorem Series.of_iso (h : Series G Y A) (e : X ≅ Y) : Series G X A := by
  have ho := surjective_of_epi e.hom
  have hi := injective_of_mono e.inv
  cases h with
  | nil hs =>
    exact .nil ⟨fun _ _ ↦ (injective_of_mono e.hom) (hs.elim _ _)⟩
  | @cons _ Z B U i f ha hb he ht =>
    refine .cons U (i ≫ e.inv) (e.hom ≫ f) (hi.comp ha) (hb.comp ho) ?_ ht
    rw [linearMap_comp,linearMap_comp,LinearMap.range_comp,LinearMap.ker_comp,he]
    exact Submodule.map_equiv_eq_comap_symm
      ((forgetLinear (P := G.pair)).mapIso e.symm).toLinearEquiv _

def EulerClass (G : UnitaryPair p q) (D : ℕ → Representations.{0} G.pair) (d : ℕ) (A : Virtual G) : Prop :=
  ∃ t ≥ d, ∃ B : ℕ → Virtual G, (∀ j, Series G (D j) (B j)) ∧
    (∀ j > t, Subsingleton (D j).V) ∧ A = ∑ j ∈ range (t+1), (-1:ℤ)^(j+d) • B j

theorem EulerClass.middle {D : ℕ → Representations.{0} G.pair} {d : ℕ}
    (h : EulerClass G D d A) (hc : ∀ j, j ≠ d → Subsingleton (D j).V)
    (e : X ≅ D d) : Series G X A := by
  obtain ⟨t,ht,B,hB,_,rfl⟩ := h
  rw [Finset.sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · rw [← two_mul,pow_mul,neg_one_sq,one_pow,one_smul]
    exact (hB d).of_iso e
  intro j _ hj
  rw [(hB j).trivial (hc j hj),smul_zero]

end Upq.Aq.Pf

end
