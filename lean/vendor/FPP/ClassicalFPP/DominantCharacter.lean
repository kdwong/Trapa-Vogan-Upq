import ClassicalFPP.InfinitesimalCharacter
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import TauCeti.LinearAlgebra.RootSystem.Positive
import Mathlib.Tactic.Module

noncomputable section

open LieAlgebra RootPairing

namespace ClassicalFPP

open scoped Classical in
/-- The positive half-sum takes the value one on every simple coroot. -/
theorem simple_coroot_complex_halfSum
    {I M N : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing I ℂ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (i : I) (hi : i ∈ b.support) :
    P.coroot' i ((1 / 2 : ℂ) • ∑ j ∈ Finset.univ.filter b.IsPos, P.root j) = 1 := by
  classical
  let S := TauCeti.posRootsFinset P b
  have his : i ∈ S := by
    simpa [S, TauCeti.posRootsFinset_eq_filter] using b.isPos_of_mem_support hi
  have hsum : ∑ j ∈ S.erase i, P.reflection i (P.root j) = ∑ j ∈ S.erase i, P.root j := by
    simpa only [P.root_reflectionPerm] using
      TauCeti.sum_posRootsFinset_erase_comp_reflectionPerm P b hi P.root
  have hsplit : (∑ j ∈ S, P.root j) = P.root i + ∑ j ∈ S.erase i, P.root j := by
    conv_lhs => rw [← Finset.insert_erase his, Finset.sum_insert (by simp)]
  let ρ := (1 / 2 : ℂ) • ∑ j ∈ S, P.root j
  have hr : P.reflection i ρ = ρ - P.root i := by
    dsimp only [ρ]
    rw [map_smul, hsplit, map_add, P.reflection_apply_self, map_sum, hsum]
    module
  rw [P.reflection_apply] at hr
  have hs : P.coroot' i ρ • P.root i = (1 : ℂ) • P.root i := by
    rw [one_smul]
    exact sub_right_inj.mp hr
  simpa only [ρ, S, TauCeti.posRootsFinset_eq_filter] using
    smul_left_injective ℂ (P.ne_zero i) hs

section Chamber

variable {ι M N : Type*} [Finite ι]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : RootPairing ι ℂ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Nonnegative pairings with the simple coroots imply nonnegative
pairings with every positive coroot. -/
theorem pairing_nonneg_of_positive {x : M}
    (hx : ∀ i ∈ b.support, 0 ≤ (P.coroot' i x).re) {i : ι} (hi : b.IsPos i) :
    0 ≤ (P.coroot' i x).re := by
  have hip : b.flip.IsPos i := (b.isPos_flip_iff P i).mpr hi
  refine hip.induction_on_add (p := fun j ↦ 0 ≤ (P.coroot' j x).re) hx ?_
  intro j k l he hj hk
  change P.coroot l = P.coroot j + P.coroot k at he
  change 0 ≤ (P.toLinearMap x (P.coroot l)).re
  rw [he, map_add, Complex.add_re]
  exact add_nonneg hj (hx k hk)

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem pairing_weyl (w : P.weylGroup) (i : ι) (x : M) :
    P.coroot' (P.weylGroupToPerm w i) (w.1.weightEquiv P P x) = P.coroot' i x := by
  have h := LinearMap.congr_fun
    (w.1.toHom.weight_coweight_transpose_apply P P (P.coroot (P.weylGroupToPerm w i))) x
  change P.coroot' (P.weylGroupToPerm w i) (w.1.weightEquiv P P x) =
    P.toLinearMap x (w.1.toHom.coweightMap (P.coroot (w.1.indexEquiv i))) at h
  rw [w.1.toHom.coroot_coweightMap_apply P P, Equiv.symm_apply_apply] at h
  exact h

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- If the inverse Weyl translate of a root is negative, the coroot pairs
negatively with the Weyl translate of a strictly dominant weight. -/
theorem pairing_neg_of_weyl_inverse_negative (w : P.weylGroup) (x : M)
    (hx : ∀ j, b.IsPos j → 0 < (P.coroot' j x).re)
    (i : ι) (hi : ¬ b.IsPos ((P.weylGroupToPerm w).symm i)) :
    (P.coroot' i (w.val.weightEquiv P P x)).re < 0 := by
  let _ := P.indexNeg
  let j := (P.weylGroupToPerm w).symm i
  have h := hx (-j) ((RootPairing.Base.IsPos.neg_iff_not b j).mpr hi)
  change 0 < (P.toLinearMap x (P.coroot (-j))).re at h
  rw [show P.coroot (-j) = -P.coroot j from P.coroot_eq_neg_iff.mpr rfl,
    map_neg, Complex.neg_re, neg_pos] at h
  have he := pairing_weyl P w j x
  rw [show P.weylGroupToPerm w j = i from Equiv.apply_symm_apply _ _] at he
  exact he ▸ h

/-- A Weyl orbit meets the closed dominant chamber in at most one real weight.
The induction removes a simple inversion, whose reflection fixes the weight. -/
theorem eq_of_weyl_of_dominant {x y : M}
    (hx : ∀ i ∈ b.support, 0 ≤ (P.coroot' i x).re)
    (hreal : ∀ i ∈ b.support, (P.coroot' i x).im = 0)
    (hy : ∀ i ∈ b.support, 0 ≤ (P.coroot' i y).re)
    (w : P.weylGroup) (hw : w.1.weightEquiv P P x = y) : x = y := by
  classical
  let _ := P.indexNeg
  suffices ∀ n (v : P.weylGroup), (TauCeti.inversions P b v).ncard = n →
      v.1.weightEquiv P P x = y → x = y from this _ w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hxy
    by_cases he : v = 1
    · simpa [he] using hxy
    obtain ⟨i, hi, hinv⟩ := TauCeti.exists_mem_support_mem_inversions_of_ne_one P b he
    let j := P.weylGroupToPerm v i
    have hj : ¬ b.IsPos j := (TauCeti.mem_inversions P b v i).mp hinv |>.2
    have hpos : b.IsPos (-j) := (RootPairing.Base.IsPos.neg_iff_not b j).mpr hj
    have hnonpos : (P.coroot' j y).re ≤ 0 := by
      have h := pairing_nonneg_of_positive P b hy hpos
      change 0 ≤ (P.toLinearMap y (P.coroot (-j))).re at h
      have hneg : P.coroot (-j) = -P.coroot j := P.coroot_eq_neg_iff.mpr rfl
      rw [hneg, map_neg, Complex.neg_re, neg_nonneg] at h
      exact h
    have hp := pairing_weyl P v i x
    change P.coroot' j (v.1.weightEquiv P P x) = P.coroot' i x at hp
    rw [hxy] at hp
    have hz : P.coroot' i x = 0 := Complex.ext
      (le_antisymm (hp ▸ hnonpos) (hx i hi)) (hreal i hi)
    let s := RootPairing.weylGroup.ofIdx P i
    have hs : s.1.weightEquiv P P x = x := by
      change (RootPairing.Equiv.reflection P i).weightEquiv P P x = x
      rw [RootPairing.Equiv.reflection_weightEquiv, P.reflection_apply, hz, zero_smul, sub_zero]
    have hlt := TauCeti.ncard_inversions_mul_ofIdx_of_mem P v b hi hinv
    change (TauCeti.inversions P b (v * s)).ncard + 1 = (TauCeti.inversions P b v).ncard at hlt
    rw [hv] at hlt
    refine ih (TauCeti.inversions P b (v * s)).ncard (by omega) (v * s) rfl ?_
    change (v.1.weightEquiv P P * s.1.weightEquiv P P) x = y
    rw [RootPairing.Equiv.weightEquiv_mul]
    simpa only [LinearEquiv.trans_apply, hs] using hxy


omit [P.IsCrystallographic] [P.IsReduced] in
/-- A weight with real coroot evaluations has a dominant Weyl translate.
The defining functional is strictly positive on the simple roots. -/
theorem exists_weyl_of_real_coroots [P.IsRootSystem] (x : M) (q : M →ₗ[ℂ] ℂ)
    (hq : ∀ i ∈ b.support, 0 < (q (P.root i)).re)
    (hx : ∀ i, (P.coroot' i x).im = 0) :
    ∃ w : P.weylGroup, ∀ i ∈ b.support, 0 ≤ (P.coroot' i (w • x)).re := by
  classical
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let _ : Fintype P.weylGroup := Fintype.ofFinite _
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ
    (fun v : P.weylGroup ↦ (q (v • x)).re) ⟨1, Finset.mem_univ _⟩
  refine ⟨w, fun i hi ↦ ?_⟩
  have hle := hw (RootPairing.weylGroup.ofIdx P i * w) (Finset.mem_univ _)
  change (q ((RootPairing.weylGroup.ofIdx P i * w) • x)).re ≤ (q (w • x)).re at hle
  rw [mul_smul] at hle
  change (q ((RootPairing.Equiv.reflection P i) • (w • x))).re ≤ (q (w • x)).re at hle
  have hs := q.map_smul (P.coroot' i (w • x)) (P.root i)
  rw [RootPairing.Equiv.reflection_smul, P.reflection_apply, map_sub, hs,
    smul_eq_mul, Complex.sub_re, Complex.mul_re] at hle
  have hreal : (P.coroot' i (w • x)).im = 0 := by
    have h := pairing_weyl P w ((P.weylGroupToPerm w).symm i) x
    change P.coroot' (P.weylGroupToPerm w ((P.weylGroupToPerm w).symm i)) (w • x) = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact hx _
  rw [hreal, zero_mul, sub_zero] at hle
  have hp : 0 ≤ (P.coroot' i (w • x)).re * (q (P.root i)).re := by linarith
  exact nonneg_of_mul_nonneg_left hp (hq i hi)


/-- A real dominant weight maximizes every weakly dominant linear evaluation
on its Weyl orbit. The second evaluation selects a dominant maximizer
when the first vanishes on a simple root. -/
theorem evaluation_re_weyl_le_of_dominant [P.IsRootSystem] (x : M)
    (q r : M →ₗ[ℂ] ℂ)
    (hq : ∀ i ∈ b.support, 0 ≤ (q (P.root i)).re)
    (hr : ∀ i ∈ b.support, 0 < (r (P.root i)).re)
    (hx : ∀ i ∈ b.support, 0 ≤ (P.coroot' i x).re)
    (hreal : ∀ i, (P.coroot' i x).im = 0) (w : P.weylGroup) :
    (q (w • x)).re ≤ (q x).re := by
  classical
  letI : Finite P.weylGroup := RootPairing.finite_weylGroup P
  letI : Fintype P.weylGroup := Fintype.ofFinite _
  let A := Finset.univ.filter (fun g : P.weylGroup ↦ (q (w • x)).re ≤ (q (g • x)).re)
  have hw : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image A (fun v ↦ (r (v • x)).re) ⟨w, hw⟩
  have hgdom : ∀ i ∈ b.support, 0 ≤ (P.coroot' i (g • x)).re := by
    intro i hi
    by_contra! hn
    let s := RootPairing.weylGroup.ofIdx P i
    have hc : (P.coroot' i (g • x)).im = 0 := by
      have he := pairing_weyl P g ((P.weylGroupToPerm g).symm i) x
      change P.coroot' (P.weylGroupToPerm g ((P.weylGroupToPerm g).symm i)) (g • x) = _ at he
      rw [Equiv.apply_symm_apply] at he
      rw [he]
      exact hreal _
    have hstep (f : M →ₗ[ℂ] ℂ) :
        (f ((s * g) • x)).re =
          (f (g • x)).re - (P.coroot' i (g • x)).re * (f (P.root i)).re := by
      rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        P.reflection_apply, map_sub, f.map_smul (P.coroot' i (g • x)), smul_eq_mul,
        Complex.sub_re, Complex.mul_re,
        hc, zero_mul, sub_zero]
    have hs : s * g ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hq' := (Finset.mem_filter.mp hg).2
      rw [hstep q]
      linarith only [hq', mul_nonpos_of_nonpos_of_nonneg hn.le (hq i hi)]⟩
    have hcontra := hmax (s * g) hs
    change (r ((s * g) • x)).re ≤ (r (g • x)).re at hcontra
    rw [hstep r] at hcontra
    linarith only [hcontra, mul_neg_of_neg_of_pos hn (hr i hi)]
  have he : x = g • x := eq_of_weyl_of_dominant P b hx (fun i _ ↦ hreal i) hgdom g rfl
  simpa only [← he] using (Finset.mem_filter.mp hg).2


/-- A nonidentity Weyl element carries a strictly dominant weight outside
the closed dominant chamber. -/
theorem weyl_eq_one_of_strictly_dominant_translate {x : M}
    (hx : ∀ i ∈ b.support, 0 < (P.coroot' i x).re)
    (w : P.weylGroup) (hy : ∀ i ∈ b.support, 0 ≤ (P.coroot' i (w • x)).re) : w = 1 := by
  classical
  let _ := P.indexNeg
  by_contra hn
  obtain ⟨i, hi, hinv⟩ := TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hn
  let j := P.weylGroupToPerm w i
  have hj : ¬ b.IsPos j := (TauCeti.mem_inversions P b w i).mp hinv |>.2
  have hp : b.IsPos (-j) := (RootPairing.Base.IsPos.neg_iff_not b j).mpr hj
  have hnonneg := pairing_nonneg_of_positive P b hy hp
  change 0 ≤ (P.toLinearMap (w • x) (P.coroot (-j))).re at hnonneg
  rw [show P.coroot (-j) = -P.coroot j from P.coroot_eq_neg_iff.mpr rfl,
    map_neg, Complex.neg_re, neg_nonneg] at hnonneg
  have he := pairing_weyl P w i x
  change P.coroot' j (w • x) = P.coroot' i x at he
  exact (not_le_of_gt (hx i hi)) (he ▸ hnonneg)


end Chamber

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C : PositiveCartan g}

/-- The shifted Harish–Chandra character determines its dominant real parameter. -/
theorem dominantRealCharacter_unique {Λ Λ' : C.DominantRealParameter}
    (h : Λ.centralCharacter = Λ'.centralCharacter) : Λ = Λ' := by
  obtain ⟨w, hw⟩ := (C.centralCharacter_eq_iff _ _).mp h
  have pair (ν : C.DominantRealParameter) (i : C.h.root) :
      C.rootSystem.coroot' i ν.val.val = (ν.pairCoroot i : ℂ) := by
    let _ := RootPairing.IsValuedIn.trans C.rootSystem ℝ ℤ
    exact (C.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ ν.val
      (C.realRootSystem.coroot i)).symm
  apply Subtype.ext
  apply Subtype.ext
  symm
  apply eq_of_weyl_of_dominant C.rootSystem C.rootBase _ _ _ w hw.symm
  · intro i hi
    simpa [pair] using Λ'.property i hi
  · intro i _
    simp [pair]
  · intro i hi
    simpa [pair] using Λ.property i hi

end ClassicalFPP
