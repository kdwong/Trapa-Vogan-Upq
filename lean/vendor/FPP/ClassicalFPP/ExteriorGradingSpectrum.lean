import ClassicalFPP.RelativeLieChain
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

open Module Module.End
open scoped BigOperators

namespace ClassicalFPP.LieCochain

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- A finite-dimensional space spanned by eigenspaces admits a basis
consisting of eigenvectors. -/
theorem exists_eigenbasis_of_iSup_eq_top (A : Module.End ℂ V)
    (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤) :
    ∃ (I : Type u) (b : Basis I ℂ V) (d : I → ℂ), ∀ i, A (b i) = d i • b i := by
  classical
  let S : Set V := {v | ∃ a : ℂ, v ∈ A.eigenspace a}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← hA]
    exact iSup_le (fun a v hv ↦ Submodule.subset_span ⟨a, hv⟩)
  let I := ↥((linearIndepOn_empty ℂ (id : V → V)).extend (Set.empty_subset S))
  let b : Basis I ℂ V := Basis.ofSpan hS
  have hb (i : I) : ∃ a : ℂ, b i ∈ A.eigenspace a :=
    Basis.ofSpan_subset hS (Set.mem_range_self i)
  choose d hd using hb
  exact ⟨I, b, d, fun i ↦ mem_eigenspace_iff.mp (hd i)⟩

section Diagonal

variable {J : Type*} [Fintype J] [DecidableEq J]
  (A : Module.End ℂ V) (b : Basis J ℂ V) (d : J → ℂ)
  (hd : ∀ i, A (b i) = d i • b i)

include hd in
/-- An operator specified by its action on a basis has the corresponding
diagonal matrix in that basis. -/
theorem eq_toLin_diagonal_of_eigenbasis :
    A = (Matrix.diagonal d).toLin b b := by
  apply b.ext
  intro i
  exact (hd i).trans (hasEigenvector_toLin_diagonal d i b).apply_eq_smul.symm

include hd in
/-- If each basis weight has real part bounded below by a given number,
the same bound holds for every eigenvalue. -/
theorem eigenspace_eq_bot_of_lt_eigenbasis_bound {c : ℝ}
    (hc : ∀ i, c ≤ (d i).re) {z : ℂ} (hz : z.re < c) :
    A.eigenspace z = ⊥ := by
  by_contra h
  have hA : A.HasEigenvalue z := h
  rw [eq_toLin_diagonal_of_eigenbasis A b d hd] at hA
  obtain ⟨i, hi⟩ := (hasEigenvalue_toLin_diagonal_iff d b).mp hA
  exact (not_lt_of_ge (hi ▸ hc i)) hz

include hd in
/-- A basis weight attained at exactly one index has a one-dimensional eigenspace. -/
theorem eigenspace_eq_span_of_unique_eigenbasis_weight (j₀ : J)
    (hunique : ∀ j, d j = d j₀ → j = j₀) :
    A.eigenspace (d j₀) = ℂ ∙ b j₀ := by
  classical
  apply le_antisymm
  · intro x hx
    have hcoord (j : J) : (b.coord j).comp A = d j • b.coord j := by
      apply b.ext
      intro k
      rw [LinearMap.comp_apply, hd, map_smul, LinearMap.smul_apply]
      by_cases h : k = j
      · subst k
        simp [Module.Basis.coord_apply]
      · simp [Module.Basis.coord_apply, Finsupp.single_apply, h]
    have hz (j : J) (hj : j ≠ j₀) : b.coord j x = 0 := by
      have hp := LinearMap.congr_fun (hcoord j) x
      rw [LinearMap.comp_apply, mem_eigenspace_iff.mp hx, map_smul,
        LinearMap.smul_apply] at hp
      by_contra hn
      exact hj (hunique j (smul_left_injective ℂ hn hp.symm))
    refine Submodule.mem_span_singleton.mpr ⟨b.coord j₀ x, ?_⟩
    apply b.repr.injective
    ext j
    by_cases hj : j = j₀
    · subst j
      simp [Module.Basis.coord_apply]
    · simpa [Finsupp.single_apply, Ne.symm hj, Module.Basis.coord_apply] using (hz j hj).symm
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_eigenspace_iff.mpr (hd j₀)))

end Diagonal

section Exterior

variable {J : Type*} [Fintype J] [LinearOrder J]
  (A : Module.End ℂ V) (b : Basis J ℂ V) (d : J → ℂ)
  (hd : ∀ i, A (b i) = d i • b i)

include hd in
/-- The weight of an exterior basis vector is the sum of the weights of
the basis vectors occurring in its exterior product. -/
theorem exteriorAction_eigenbasis (n : ℕ) (S : Set.powersetCard J n) :
    exteriorAction A n (b.exteriorPower n S) =
      (∑ i ∈ S.val, d i) • b.exteriorPower n S := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorAction_apply]
  let f := Set.powersetCard.ofFinEmbEquiv.symm S
  change (∑ i : Fin n, exteriorPower.ιMulti ℂ n (Function.update (fun j ↦ b (f j)) i
    (A (b (f i))))) = _
  simp_rw [hd, AlternatingMap.map_update_smul, Function.update_eq_self]
  rw [← Finset.sum_smul]
  have hS : Finset.univ.map f.toEmbedding = S.val := by
    have h := congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb] using h
  rw [← hS, Finset.sum_map]
  rfl

include hd in
/-- The exterior tensor containing every positive basis weight is the
unique highest real grading line when all basis weights have nonzero real part. -/
theorem exteriorAction_eigenspace_eq_pos_span {n : ℕ} (S : Set.powersetCard J n)
    (hzero : ∀ i, (d i).re ≠ 0)
    (hS : S.val = Finset.univ.filter (fun i ↦ 0 < (d i).re)) :
    (exteriorAction A n).eigenspace (∑ i ∈ S.val, d i) = ℂ ∙ b.exteriorPower n S := by
  classical
  let w (T : Set.powersetCard J n) : ℂ := ∑ i ∈ T.val, d i
  apply eigenspace_eq_span_of_unique_eigenbasis_weight (exteriorAction A n) (b.exteriorPower n) w
    (exteriorAction_eigenbasis A b d hd n) S
  intro T he
  let f (i : J) : ℝ := (if i ∈ S.val then (d i).re else 0) -
    (if i ∈ T.val then (d i).re else 0)
  have hsum : (∑ i, f i) = 0 := by
    have hr := congrArg Complex.re he
    change (∑ i ∈ T.val, d i).re = (∑ i ∈ S.val, d i).re at hr
    rw [Complex.re_sum, Complex.re_sum] at hr
    unfold f
    rw [Finset.sum_sub_distrib]
    simp only [← Finset.sum_filter]
    simpa using sub_eq_zero.mpr hr.symm
  have hn (i : J) : 0 ≤ f i := by
    have hmem : i ∈ S.val ↔ 0 < (d i).re := by simp [hS]
    unfold f
    by_cases hs : i ∈ S.val
    · rw [if_pos hs]
      split_ifs
      · simp
      · exact sub_nonneg.mpr (hmem.mp hs).le
    · rw [if_neg hs]
      split_ifs
      · exact sub_nonneg.mpr (le_of_not_gt (fun hi ↦ hs (hmem.mpr hi)))
      · simp
  apply Subtype.ext
  ext i
  have hz : f i = 0 := le_antisymm
    ((Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)).trans_eq hsum) (hn i)
  unfold f at hz
  by_cases ht : i ∈ T.val <;> by_cases hs : i ∈ S.val
  · exact iff_of_true ht hs
  · exfalso
    exact hzero i (by simpa only [if_neg hs, if_pos ht, zero_sub, neg_eq_zero] using hz)
  · exfalso
    exact hzero i (by simpa only [if_pos hs, if_neg ht, sub_zero] using hz)
  · exact iff_of_false ht hs

include hd in
/-- Every infinitesimal exterior weight is bounded below by the sum of
the negative parts of all the original basis weights. -/
theorem exteriorAction_eigenspace_lower_bound (n : ℕ) :
    (⨆ z : ℂ, (exteriorAction A n).eigenspace z) = ⊤ ∧
      ∀ z : ℂ, z.re < (∑ i : J, min 0 (d i).re) →
        (exteriorAction A n).eigenspace z = ⊥ := by
  classical
  let B := b.exteriorPower n
  let wt : Set.powersetCard J n → ℂ := fun S ↦ ∑ i ∈ S.val, d i
  have hA (S : Set.powersetCard J n) : exteriorAction A n (B S) = wt S • B S :=
    exteriorAction_eigenbasis A b d hd n S
  constructor
  · rw [eq_toLin_diagonal_of_eigenbasis (exteriorAction A n) B wt hA]
    exact Matrix.iSup_eigenspace_toLin_diagonal_eq_top wt B
  · intro z hz
    apply eigenspace_eq_bot_of_lt_eigenbasis_bound (exteriorAction A n) B wt hA _ hz
    intro S
    let m : J → ℝ := fun i ↦ min 0 (d i).re
    have hsd := Finset.sum_sdiff (f := m) (Finset.subset_univ S.val)
    have hneg : ∑ i ∈ Finset.univ \ S.val, m i ≤ 0 :=
      Finset.sum_nonpos (fun i _ ↦ min_le_left _ _)
    have hmono : ∑ i ∈ S.val, m i ≤ ∑ i ∈ S.val, (d i).re :=
      Finset.sum_le_sum (fun i _ ↦ min_le_right _ _)
    change (∑ i, m i) ≤ (∑ i ∈ S.val, d i).re
    rw [Complex.re_sum, ← hsd]
    linarith

end Exterior

end ClassicalFPP.LieCochain
