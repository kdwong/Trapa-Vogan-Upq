import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Complete reducibility for a finite direct sum, by successive invariants in the existing rank-one theorem. -/

noncomputable section
open LieAlgebra LieModule
open scoped DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

universe v
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (L : I → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℂ (L i)]

/-- The invariant-vector criterion for complete reducibility passes to finite direct sums. -/
theorem hasInvariantOutsideIrreducible_finiteDirectSum
    (h : ∀ i, TauCeti.HasInvariantOutsideIrreducible.{v} ℂ (L i)) :
    TauCeti.HasInvariantOutsideIrreducible.{v} ℂ (⨁ i, L i) := by
  classical
  unfold TauCeti.HasInvariantOutsideIrreducible
  intro V _ _ _ _ _ N hN htriv _ _
  let j := DirectSum.lieAlgebraOf ℂ I L
  have finite_invariants (s : Finset I) :
      ∃ v : V, v ∉ N ∧ ∀ i ∈ s, ∀ x : L i, ⁅j i x, v⁆ = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      have hn : ∃ v : V, v ∉ N := by
        by_contra! hn
        apply hN
        exact top_unique (fun v _ ↦ hn v)
      obtain ⟨v, hv⟩ := hn
      exact ⟨v, hv, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨v, hvN, hv⟩ := ih
      letI : LieRingModule (L i) V := LieRingModule.compLieHom V (j i)
      letI : LieModule ℂ (L i) V := LieModule.compLieHom V (j i)
      let S : LieSubmodule ℂ (L i) V :=
        { carrier := {w | ∀ k ∈ s, ∀ x : L k, ⁅j k x, w⁆ = 0}
          zero_mem' := by intro k hk x; exact lie_zero _
          add_mem' := by
            intro a b ha hb k hk x
            rw [lie_add, ha k hk x, hb k hk x, add_zero]
          smul_mem' := by
            intro a w hw k hk x
            rw [lie_smul, hw k hk x, smul_zero]
          lie_mem := by
            intro y w hw k hk x
            change ⁅j k x, ⁅j i y, w⁆⁆ = 0
            have hki : k ≠ i := fun he ↦ hi (he ▸ hk)
            have hc : ⁅j k x, j i y⁆ = 0 :=
              DirectSum.lie_of_of_ne L hki x y
            rw [leibniz_lie, hc, zero_lie, hw k hk x, lie_zero, zero_add] }
      let Q : LieSubmodule ℂ (L i) V :=
        { N.toSubmodule with
          lie_mem := by
            intro x w _
            exact htriv (j i x) w }
      let R := Q.comap S.incl
      have hR : R ≠ ⊤ := by
        intro he
        have hm : (⟨v, hv⟩ : S) ∈ R := he.symm ▸ LieSubmodule.mem_top _
        exact hvN hm
      obtain ⟨w, hwN, hw⟩ := TauCeti.HasInvariantOutsideIrreducible.exists_invariant_notMem (h i) R hR (by
        intro x a
        change ⁅j i x, (a : V)⁆ ∈ N
        exact htriv (j i x) a)
      refine ⟨(w : V), hwN, ?_⟩
      intro k hk x
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact congrArg Subtype.val (hw x)
      · exact w.property k hk x
  obtain ⟨v, hvN, hv⟩ := finite_invariants Finset.univ
  refine ⟨v, hvN, fun x ↦ ?_⟩
  induction x using DirectSum.induction_on with
  | zero => exact zero_lie v
  | of i x => exact hv i (Finset.mem_univ _) x
  | add x y hx hy => rw [add_lie, hx, hy, add_zero]

/-- Every Lie submodule of a finite-dimensional module for a finite product
of copies of $\mathfrak{sl}_2(\mathbb C)$ has an invariant complement. -/
theorem exists_isCompl_finite_sl2
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (⨁ _ : I, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (⨁ _ : I, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V]
    [FiniteDimensional ℂ V]
    (N : LieSubmodule ℂ (⨁ _ : I, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V) :
    ∃ C : LieSubmodule ℂ (⨁ _ : I, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V, IsCompl N C := by
  have h : TauCeti.HasInvariantOutsideIrreducible.{v} ℂ
      (⨁ _ : I, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    hasInvariantOutsideIrreducible_finiteDirectSum
    (fun _ : I ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (fun _ ↦ TauCeti.hasInvariantOutsideIrreducible_of_toLieSubalgebra_eq_top
      (t := TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1))
      (TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := ℂ)
        (zero_ne_one : (0 : Fin 2) ≠ 1)))
  exact TauCeti.HasInvariantOutsideIrreducible.exists_isCompl h N

end ClassicalFPP
