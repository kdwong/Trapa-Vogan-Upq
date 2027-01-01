import Upq.Aq.SeriesExact
import SharedGK.Subquotients.Subobjects

/-! # Composition factors and simple subquotients -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair} {A : Virtual G}

theorem single_iso {U V : SimpleObject G} (h : singletonClass G U = singletonClass G V) :
    Nonempty (U.val ≅ V.val) := by
  have he : (Quot.mk _ U : Class G) = Quot.mk _ V :=
    Finsupp.single_left_injective (one_ne_zero : (1:ℤ) ≠ 0) h
  exact Quotient.exact (s := Setoid.comap Subtype.val
    (CategoryTheory.isIsomorphicSetoid (Representations.{0} G.pair))) (a := U) (b := V) he

theorem Series.subquotient_iff (h : Series G X A) (V : SimpleObject G) :
    V.val.IsSubquotient X ↔ A (Quot.mk _ V) ≠ 0 := by
  constructor
  · rintro ⟨N,i,f,hi,hf⟩
    have s : ExactPair i (cokernelProjection i) :=
      ⟨hi,cokernelProjection_surjective i,(ker_cokernelProjection i).symm⟩
    obtain ⟨B,C,hB,hC,rfl⟩ := s.cut h
    have := V.property.2.1
    have hn : f ≠ 0 := fun e ↦ LinearMap.ne_zero_of_surjective hf (congrArg linearMap e)
    have hl : singletonClass G V ≤ B+C :=
      (hB.quotient_le f hn).trans (le_add_of_nonneg_right hC.nonneg)
    have ht := hl (Quot.mk _ V)
    rw [singletonClass,Finsupp.single_eq_same] at ht
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  induction h with
  | nil => exact fun hn ↦ (hn rfl).elim
  | @cons X Y B U i f hi hf he hY ih =>
    intro hn
    by_cases e : (Quot.mk _ U : Class G) = Quot.mk _ V
    · obtain ⟨g⟩ := single_iso (G := G) (U := U) (V := V)
        (by rw [singletonClass,singletonClass,e])
      exact ⟨X,𝟙 _,f ≫ g.hom,Function.injective_id,(surjective_of_epi g.hom).comp hf⟩
    rw [Finsupp.add_apply,singletonClass,Finsupp.single_eq_of_ne (Ne.symm e),add_zero] at hn
    obtain ⟨N,j,g,hj,hg⟩ := ih hn
    exact ⟨N,j ≫ i,g,hi.comp hj,hg⟩

/-- If a simple module can occur in only one degree, its coefficient
in the centered Euler characteristic is its ordinary multiplicity. -/
theorem EulerClass.subquotient_iff {D : ℕ → Representations.{0} G.pair} {d : ℕ}
    (h : EulerClass G D d A) (V : SimpleObject G)
    (hd : ∀ n, V.val.IsSubquotient (D n) → n = d) :
    V.val.IsSubquotient (D d) ↔ A (Quot.mk _ V) ≠ 0 := by
  obtain ⟨t,ht,B,hB,_,rfl⟩ := h
  rw [(hB d).subquotient_iff,Finsupp.finsetSum_apply,
    sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · rw [← two_mul,pow_mul,neg_one_sq,one_pow,one_smul]
  intro n _ hn
  have e : B n (Quot.mk _ V) = 0 := by
    by_contra h
    exact hn (hd n (((hB n).subquotient_iff V).mpr h))
  rw [Finsupp.smul_apply,e,smul_zero]

end Upq.Aq.Pf
end
