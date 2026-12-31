import Upq.Aq.LeviConstituents

/-! # Existence of the Euler class of finite-dimensional cohomological induction -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  (Z : Representations.{0} P.pair)

theorem euler_zero (hz : Subsingleton Z.V) : HasEuler P Z 0 := by
  have h (j : ℕ) :
      Subsingleton ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z).V := by
    have : (derived P j).Additive := by
      unfold derived zuckermanDerived
      exact SectionTen.derived_additive _ _
    exact (zero_iff _).mp ((derived P j).map_isZero
      (P.N.normalizedCoinductionFunctor.map_isZero ((zero_iff _).mpr hz)))
  exact ⟨_,le_rfl,fun _ ↦ 0,fun j ↦ .nil (h j),fun j _ ↦ h j,by simp⟩

def stableLevi (S : Submodule ℂ Z.V)
    (hs : ∀ i j w, w ∈ S → P.normalized Z (P.matrixUnit i j) w ∈ S) :
    Z.StableSubmodule :=
  (show ConnectedPair P.pair from P.realized.connected).stable Z S (by
    intro x v hv
    have h : P.normalized Z x v ∈ S := by
      rw [P.as_sum x]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
      exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.smul_mem _ (hs i j v hv)
    rw [P.normalized_apply] at h
    exact (S.add_mem_iff_left (S.smul_mem _ hv)).mp h)

def HasFactors (X : Representations.{0} P.pair) : Prop :=
  ∃ A, HasEuler P X A ∧ ∃ n, Constituents P n (inducing P (Equiv.refl _) X) A

theorem finite_factors (hz : FiniteDimensional ℂ Z.V) : HasFactors P Z := by
  suffices ∀ n, ∀ X : Representations.{0} P.pair, Module.finrank ℂ X.V = n →
      FiniteDimensional ℂ X.V → HasFactors P X from this _ Z rfl hz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hX hfin
    rcases subsingleton_or_nontrivial X.V with ht|ht
    · refine ⟨_,euler_zero P X ht,0,?_⟩
      rw [inducing_trivial P hfin ht]
      exact .nil
    by_cases hs : NoProper P (P.normalized X)
    · obtain ⟨A,hA⟩ := euler_of_simple X hs
      refine ⟨A,hA,1,?_⟩
      simpa using Constituents.cons (.simple X hfin ht hs hA) .nil
    unfold NoProper at hs
    push Not at hs
    obtain ⟨S,hS,hb,hu⟩ := hs
    let T := stableLevi P X S hS
    have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hu)
    rw [finrank_top] at hl
    have hp : 0 < Module.finrank ℂ S := Module.finrank_pos_iff.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr hb)
    have he := S.finrank_quotient_add_finrank
    have hT : FiniteDimensional ℂ T.asGK.V := inferInstanceAs (FiniteDimensional ℂ S)
    have hQ : FiniteDimensional ℂ T.quotientGK.V := inferInstanceAs (FiniteDimensional ℂ (X.V ⧸ S))
    obtain ⟨A,hA,m,hm⟩ := ih (Module.finrank ℂ S) (by omega) T.asGK rfl hT
    obtain ⟨C,hC,k,hk⟩ := ih (Module.finrank ℂ (X.V ⧸ S)) (by omega) T.quotientGK rfl hQ
    let i : T.asGK ⟶ X := ofMap T.inclusion T.inclusion_intertwines
    let f : X ⟶ T.quotientGK := ofMap T.projection T.projection_intertwines
    have eq : (linearMap i).range = (linearMap f).ker := S.range_subtype.trans S.ker_mkQ.symm
    refine ⟨_,euler_extension P i f Subtype.val_injective S.mkQ_surjective eq hA hC,m+k,?_⟩
    rw [inducing_exact P i f Subtype.val_injective S.mkQ_surjective eq hfin hT hQ]
    exact hm.add hk

theorem finite_euler (hz : FiniteDimensional ℂ Z.V) : ∃ A, HasEuler P Z A :=
  (finite_factors P Z hz).imp fun _ h ↦ h.1

theorem euler_congr (X Y : Representations.{0} P.pair)
    (hx : FiniteDimensional ℂ X.V) (hy : FiniteDimensional ℂ Y.V)
    (he : inducing P (Equiv.refl _) X = inducing P (Equiv.refl _) Y)
    {A B} (ha : HasEuler P X A) (hb : HasEuler P Y B) : A = B := by
  obtain ⟨_,hU,m,hm⟩ := finite_factors P X hx
  obtain ⟨_,hV,n,hn⟩ := finite_factors P Y hy
  rw [he] at hm
  exact (EulerClass.unique ha hU).trans ((hm.unique hn).trans (EulerClass.unique hV hb))

end Upq.Aq.Pf.WeylTensor
end
