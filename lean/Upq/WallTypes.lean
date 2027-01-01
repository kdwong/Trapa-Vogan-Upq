import Upq.RealRootReduction
import SharedGK.Subquotients.SubquotientCriterion

/-! # Lowest compact types on singular real hyperplanes -/

noncomputable section
open ClassicalFPP CategoryTheory Equiv
open scoped Classical
namespace Upq
open Aq.Pf.Isotropic Angular Representations
variable {p q : ℕ} {G : UnitaryPair p q} {T U X : Representations.{0} G.pair}

/-- Knapp, Theorem 15.9, applied to the unitary minimal principal
series. A lowest compact type of any constituent has minimum norm
in the full induced module. -/
axiom External.unitaryLowest {γ : Weight q} {σ : Perm (Fin q)}
    (hu : Principal G U γ 0 σ) (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hs : X.IsSubquotient U) {μ : Dominant p q} : G.Lowest X μ → G.Lowest U μ

theorem UnitaryPair.SimpleQuotient.nonzero (Q : G.SimpleQuotient T) : Q.projection ≠ 0 := by
  let := Q.simple.1
  obtain ⟨x,hx⟩ := exists_ne (0 : Q.Y.V)
  obtain ⟨v,hv⟩ := Q.onto x
  intro h
  rw [h,linearMap_zero,LinearMap.zero_apply] at hv
  exact hx hv.symm

theorem Decomposition.restrict {n : ℕ} {V : Fin n → Representations.{0} G.pair}
    (h : Decomposition T V) (Q : G.SimpleQuotient T) :
    ∃ i, ∃ R : G.SimpleQuotient (V i), R.Y = Q.Y := by
  obtain ⟨ι,π,_,_,he⟩ := h
  have hn : ∃ i, ι i ≫ Q.projection ≠ 0 := by
    by_contra! hz
    apply Q.nonzero
    calc
      Q.projection = (∑ i, π i ≫ ι i) ≫ Q.projection := by rw [he,Category.id_comp]
      _ = 0 := by simp [Preadditive.sum_comp,Category.assoc,hz]
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,⟨Q.Y,Q.hc,Q.simple,_,Q.simple.surjective _ hi⟩,rfl⟩

namespace WeakStandards
variable (S : WeakStandards G) {γ : Weight q} {σ : Perm (Fin q)}

/-- Restrict the quotient to a nonzero summand. At zero the same
summand still embeds, since the removed coordinate was zero. -/
theorem survives (hu : Principal G U γ 0 σ) {r : ℕ} {Z : (S.factor r).HC} (hZ : S.limits Z)
    (δ : Weight r) (ν : Fin r → ℝ) (Q : G.SimpleQuotient ((S.induce δ ν).obj Z))
    (a : (S.induce δ 0).obj Z ⟶ U) (b : U ⟶ (S.induce δ 0).obj Z)
    (hab : a ≫ b = 𝟙 _) : ∃ μ, G.Lowest U μ ∧ G.Occurs Q.Y μ := by
  by_cases hr : ∀ i, Odd (δ i - (remaining p q r : ℤ)) → ν i ≠ 0
  · have := mono_of_mono_fac hab
    have := epi_of_epi_fac hab
    obtain ⟨Y⟩ := G.simpleQuotient_of_nontrivial _ (S.hc hZ δ 0) (S.nonzero hZ δ)
    obtain ⟨μ,hμ⟩ := G.exists_lowest _ Y.hc Y.simple
    have hs : Y.Y.IsSubquotient U := ⟨_,a,Y.projection,injective_of_mono a,Y.onto⟩
    have h := External.unitaryLowest hu Y.hc Y.simple hs hμ
    refine ⟨μ,h,S.langlands hZ hr Q μ ⟨(S.compact hZ δ ν μ).mpr
      (Y.occurs (S.hc hZ δ 0) hμ.1),fun τ hτ ↦ h.2 τ ?_⟩⟩
    exact UnitaryPair.occurs_of_surjective (morphism_intertwines b) (surjective_of_epi b)
      ((S.compact hZ δ ν τ).mp hτ)
  push Not at hr
  obtain ⟨i,hi,hν⟩ := hr
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    obtain ⟨n,_,Y,hY,hc⟩ := S.schmid hZ (γ := δ) (i := i) hi
    obtain ⟨j,R,hR⟩ := (hc ν hν).restrict Q
    obtain ⟨ι,π,hπ,_,_⟩ := hc 0 rfl
    rw [← hR]
    exact survives hu (hY j) (δ ∘ i.succAbove) (ν ∘ i.succAbove) R (ι j ≫ a) (b ≫ π j)
      (by rw [Category.assoc,← Category.assoc a,hab,Category.id_comp,hπ]; rfl)
termination_by r

end WeakStandards
end Upq
end
