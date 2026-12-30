import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixRootOperators
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.OppositeWeightWordBound
import Mathlib.Data.Fin.Rev
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem positive_single_mem_upper (i j : Fin (n + 1)) (hij : i < j) :
    Matrix.single i j (1 : ℂ) ∈ matrixUpperLie (n + 1) := by
  intro k l hlk
  change (if i = k ∧ j = l then (1 : ℂ) else 0) = 0
  apply if_neg
  rintro ⟨rfl, rfl⟩
  exact (not_lt_of_ge hij.le) hlk

private theorem positive_single_upper_weight (μ : Fin (n + 1) → ℂ)
    (i j : Fin (n + 1)) (hij : i < j) :
    matrixUpperWeight (n + 1) μ ⟨Matrix.single i j 1, positive_single_mem_upper i j hij⟩ = 0 := by
  change (∑ k, μ k * (Matrix.single i j (1 : ℂ)) k k) = 0
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.single_apply]
  split_ifs with h
  · exact False.elim (hij.ne (h.1.trans h.2.symm))
  · exact mul_zero _

/-- The defining simple-root powers and the upper triangular inducing
character imply local nilpotence of both opposite simple root operators. -/
theorem matrixVerma_simple_root_local_nilpotence (μ : Fin (n + 1) → ℂ)
    (N : Submodule U (matrixVerma (n + 1) μ))
    (hpow : ∀ a : Fin n, ∃ m : ℕ,
      (ι (Matrix.single a.succ a.castSucc 1) : U) ^ m •
        compactLieInducedGenerator (matrixUpperLie (n + 1)) (matrixUpperScalarAction (n + 1) μ) 1 ∈ N)
    (a : Fin n) (v : matrixVerma (n + 1) μ ⧸ N) :
    (∃ k : ℕ, (ι (Matrix.single a.castSucc a.succ 1) : U) ^ k • v = 0) ∧
      ∃ k : ℕ, (ι (Matrix.single a.succ a.castSucc 1) : U) ^ k • v = 0 := by
  let b := matrixUpperLie (n + 1)
  let d := matrixUpperScalarAction (n + 1) μ
  let E : b := ⟨Matrix.single a.castSucc a.succ 1,
    positive_single_mem_upper _ _ a.castSucc_lt_succ⟩
  have hdE : d E 1 = 0 := by
    change matrixUpperWeight (n + 1) μ E * 1 = 0
    rw [positive_single_upper_weight μ _ _ a.castSucc_lt_succ, zero_mul]
  have hE := compactLieInducedGenerator_intertwines b d E 1
  rw [hdE, map_zero] at hE
  have hEN : (ι (Matrix.single a.castSucc a.succ 1) : U) ^ 1 •
      compactLieInducedGenerator b d 1 ∈ N := by
    rw [pow_one, show (ι (Matrix.single a.castSucc a.succ (1 : ℂ)) : U) •
      compactLieInducedGenerator b d 1 = 0 from hE]
    exact N.zero_mem
  obtain ⟨m, hm⟩ := hpow a
  exact ⟨exists_enveloping_pow_smul_eq_zero_on_lieInduced_quotient b d N _
      (matrixSingle_ad_nilpotent (n + 1) _ _ a.castSucc_lt_succ.ne) 1 hEN v,
    exists_enveloping_pow_smul_eq_zero_on_lieInduced_quotient b d N _
      (matrixSingle_ad_nilpotent (n + 1) _ _ a.castSucc_lt_succ.ne.symm) m hm v⟩

/-- A quotient of the actual general linear Verma module is finite
dimensional when a power of every negative simple root kills its generator. -/
theorem matrixVerma_quotient_finite (μ : Fin (n + 1) → ℂ)
    (N : Submodule U (matrixVerma (n + 1) μ))
    (hpow : ∀ a : Fin n, ∃ m : ℕ,
      (ι (Matrix.single a.succ a.castSucc 1) : U) ^ m •
        compactLieInducedGenerator (matrixUpperLie (n + 1)) (matrixUpperScalarAction (n + 1) μ) 1 ∈ N) :
    Module.Finite ℂ (matrixVerma (n + 1) μ ⧸ N) := by
  let V := matrixVerma (n + 1) μ ⧸ N
  letI : LieRingModule M V := asLieRingModule ℂ M V
  letI : LieModule ℂ M V := asLieModule ℂ M V
  have hact (X : M) (k : ℕ) (v : V) :
      (toEnd ℂ M V X ^ k) v = (ι X : U) ^ k • v := by
    induction k with
    | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
    | succ k ih =>
      simp only [pow_succ', Module.End.mul_apply, ih, mul_smul]
      rfl
  have hN (a : Fin n) :
      (∀ v : V, ∃ k : ℕ, (toEnd ℂ M V (Matrix.single a.castSucc a.succ 1) ^ k) v = 0) ∧
      (∀ v : V, ∃ k : ℕ, (toEnd ℂ M V (Matrix.single a.succ a.castSucc 1) ^ k) v = 0) := by
    constructor <;> intro v
    · obtain ⟨k, hk⟩ := (matrixVerma_simple_root_local_nilpotence μ N hpow a v).1
      exact ⟨k, (hact _ k v).trans hk⟩
    · obtain ⟨k, hk⟩ := (matrixVerma_simple_root_local_nilpotence μ N hpow a v).2
      exact ⟨k, (hact _ k v).trans hk⟩
  let v₀ : V := N.mkQ (compactLieInducedGenerator (matrixUpperLie (n + 1))
    (matrixUpperScalarAction (n + 1) μ) 1)
  let word (xs : List (MatrixLowerIndex (n + 1))) : V :=
    pbwMonomial ℂ M (fun p ↦ (matrixLowerBasis (n + 1) p : M)) xs • v₀
  obtain ⟨hspan, hword⟩ := matrixVerma_quotient_weight_words (n + 1) μ N
  let H : matrixDiagonalLie (n + 1) :=
    matrixDiagonalParameter (n + 1) (fun i ↦ ((n - i.val : ℕ) : ℂ))
  let H' := matrixDiagonalPermute (n + 1) Fin.revPerm H
  have hH (i : Fin (n + 1)) : H.val i i = ((n - i.val : ℕ) : ℂ) := by
    simp [H, matrixDiagonalParameter]
  have hH' (i : Fin (n + 1)) : H'.val i i = (i.val : ℂ) := by
    rw [show H' = matrixDiagonalPermute (n + 1) Fin.revPerm H from rfl,
      matrixDiagonalPermute_diagonal, Fin.revPerm_symm]
    change H.val i.rev i.rev = _
    rw [hH]
    congr 1
    simp only [Fin.val_rev]
    omega
  have ha (p : MatrixLowerIndex (n + 1)) : (matrixLowerWeight (n + 1) p H).re ≤ 0 := by
    change (H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2).re ≤ 0
    rw [hH, hH, Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
    apply sub_nonpos.mpr
    exact_mod_cast Nat.sub_le_sub_left p.property.le n
  have hb (p : MatrixLowerIndex (n + 1)) : 1 ≤ (matrixLowerWeight (n + 1) p H').re := by
    change 1 ≤ (H'.val p.val.1 p.val.1 - H'.val p.val.2 p.val.2).re
    rw [hH', hH', Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
    have hp : (p.val.2.val : ℝ) + 1 ≤ (p.val.1.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt p.property
    linarith
  have heval (xs : List (MatrixLowerIndex (n + 1))) (Y : matrixDiagonalLie (n + 1)) :
      ((xs.map (matrixLowerWeight (n + 1))).sum) Y =
        (xs.map fun p ↦ matrixLowerWeight (n + 1) p Y).sum := by
    induction xs with
    | nil => rfl
    | cons p xs ih => simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
  apply moduleFinite_of_spanning_weight_words_of_opposite_bound
    (toEnd ℂ M V (H : M)) word hspan (matrixRowWeight (n + 1) μ H)
    (matrixRowWeight (n + 1) μ H') (fun p ↦ matrixLowerWeight (n + 1) p H)
    (fun p ↦ matrixLowerWeight (n + 1) p H') ha 1 (by norm_num) hb
    (fun xs ↦ hword xs H)
  intro xs hxs
  let ξ := matrixRowWeight (n + 1) μ + (xs.map (matrixLowerWeight (n + 1))).sum
  have hξ : ∀ Y : matrixDiagonalLie (n + 1), ⁅(Y : M), word xs⁆ = ξ Y • word xs := by
    intro Y
    rw [asLieRingModule_bracket ℂ M V (Y : M) (word xs)]
    simpa only [ξ, LinearMap.add_apply, heval] using hword xs Y
  obtain ⟨u, hu, hξu⟩ := matrix_weight_permutation hN Fin.revPerm ξ (word xs) hxs hξ
  refine ⟨u, hu, ?_⟩
  simpa only [LieModule.toEnd_apply_apply, LinearMap.comp_apply, ξ, LinearMap.add_apply,
    heval] using hξu H

end ClassicalFPP.SectionFour
