import ClassicalFPP.InfinitesimalCharacter
import ClassicalFPP.PBWAdjointSymbol
import ClassicalFPP.WeightedPolynomialDerivations
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.NegativeRootPBWBasis

noncomputable section

open LieAlgebra LieModule MvPolynomial Langlands.RealCoveringGroups
open scoped BigOperators

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] [Fintype I] [LinearOrder I]
  (C : PositiveCartan g) (b : Module.Basis I ℂ g) (α : I → Module.Dual ℂ C.h)

variable (hb : ∀ i (Y : C.h), ⁅(Y : g), b i⁆ = α i Y • b i)

local notation "P" => MvPolynomial I ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ψ" => weightedHomogeneousComponent (R := ℂ)

/-- Polynomial degree contributed by a Cartan weight basis vector is zero
for Cartan vectors and one for root vectors. -/
def cartanRootDegree (i : I) : ℕ := by
  classical
  exact if α i = 0 then 0 else 1

omit [Fintype I] in
include hb in
private theorem weight_of_nonzero_coordinate (y : g) (a : Module.Dual ℂ C.h)
    (ha : ∀ Y : C.h, ⁅(Y : g), y⁆ = a Y • y) (i : I) (hi : b.repr y i ≠ 0) :
    α i = a := by
  classical
  ext Y
  let D := LieAlgebra.ad ℂ g (Y : g)
  have eq : (b.coord i).comp D = (α i Y) • b.coord i := by
    apply b.ext
    intro j
    change b.coord i ⁅(Y : g), b j⁆ = _
    rw [hb, map_smul, LinearMap.smul_apply]
    by_cases e : i = j
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne e]
  have e := DFunLike.congr_fun eq y
  change b.coord i ⁅(Y : g), y⁆ = α i Y * b.repr y i at e
  rw [ha, map_smul, Module.Basis.coord_apply, smul_eq_mul] at e
  exact (mul_right_cancel₀ hi e).symm

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] [LinearOrder I] in
private theorem linearSymbol_eq_sum (y : g) :
    pbwLinearSymbol b y = ∑ j : I, b.repr y j • (X j : P) := by
  have e := congrArg (pbwLinearSymbol b) (b.sum_repr y)
  simpa only [map_sum, map_smul, pbwLinearSymbol, Module.Basis.constr_basis] using e.symm

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] [LinearOrder I] in
private theorem coeff_linearSymbol (y : g) (j : I) :
    coeff (Finsupp.single j 1) (pbwLinearSymbol b y) = b.repr y j := by
  classical
  rw [linearSymbol_eq_sum, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_smul, coeff_X]
  · intro i _ hi
    have he : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 :=
      fun h ↦ hi (Finsupp.single_left_injective one_ne_zero h)
    simp [coeff_smul, coeff_X, he]
  · simp

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] [LinearOrder I] in
private theorem linearSymbol_ne_zero {y : g} (hy : y ≠ 0) : pbwLinearSymbol b y ≠ 0 := by
  intro h
  apply hy
  apply b.repr.injective
  rw [map_zero]
  ext j
  have e := congrArg (coeff (Finsupp.single j 1)) h
  rw [coeff_linearSymbol b, coeff_zero] at e
  exact e

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] [LinearOrder I] in
private theorem weighted_linearSymbol (w : I → ℕ) (k : ℕ) (y : g) :
    ψ w k (pbwLinearSymbol b y) =
      ∑ j : I, if w j = k then b.repr y j • (X j : P) else 0 := by
  rw [linearSymbol_eq_sum b, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_X ℂ w j)]
  by_cases he : w j = k
  · simp [he]
  · simp [he, Ne.symm he]

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] [LinearOrder I] in
private theorem linearSymbol_weight_split (w : I → ℕ) (hw : ∀ i, w i ≤ 1) (y : g) :
    ψ w 0 (pbwLinearSymbol b y) + ψ w 1 (pbwLinearSymbol b y) = pbwLinearSymbol b y := by
  rw [weighted_linearSymbol b, weighted_linearSymbol b, ← Finset.sum_add_distrib,
    linearSymbol_eq_sum b]
  apply Finset.sum_congr rfl
  intro j _
  have h := hw j
  by_cases hj : w j = 0
  · simp [hj]
  · have : w j = 1 := by omega
    simp [this]

include hb in
private theorem weightZero_linearSymbol_of_weight (y : g) (a : Module.Dual ℂ C.h)
    (ha : ∀ Y : C.h, ⁅(Y : g), y⁆ = a Y • y) :
    letI := Classical.propDecidable
    ψ (C.cartanRootDegree α) 0 (pbwLinearSymbol b y) =
      if a = 0 then pbwLinearSymbol b y else 0 := by
  classical
  rw [weighted_linearSymbol b]
  by_cases h : a = 0
  · rw [if_pos h, linearSymbol_eq_sum b]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b.repr y i = 0
    · simp [hi]
    · simp [cartanRootDegree, C.weight_of_nonzero_coordinate b α hb y a ha i hi, h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : b.repr y i = 0
    · simp [hi]
    · simp [cartanRootDegree, C.weight_of_nonzero_coordinate b α hb y a ha i hi, h]

omit [Fintype I] in
include hb in
private theorem eq_index_of_same_nonzero_weight (i j : I) (hi : α i ≠ 0) (h : α j = α i) :
    j = i := by
  classical
  obtain ⟨β, hβ⟩ := exists_root_of_nonzero_root_eigenvector C.h (α i) hi
    (b i) (b.ne_zero i) (hb i)
  have hiR : b i ∈ rootSpace C.h (β.1 : C.h → ℂ) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro Y
    change ⁅(Y : g), b i⁆ = (β.1 : Module.Dual ℂ C.h) Y • b i
    rw [hβ, hb]
  have hjR : b j ∈ rootSpace C.h (β.1 : C.h → ℂ) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro Y
    change ⁅(Y : g), b j⁆ = (β.1 : Module.Dual ℂ C.h) Y • b j
    rw [hβ, hb, h]
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one
    (IsKilling.finrank_rootSpace_eq_one β.1 (C.h.isNonZero_coe_root β))
    (x := ⟨b i, hiR⟩) (fun h ↦ b.ne_zero i (congrArg Subtype.val h)) ⟨b j, hjR⟩
  have e : r • b i = b j := congrArg Subtype.val hr
  have e' := congrArg (fun y : g ↦ b.repr y j) e
  by_contra hji
  simp [hji, Module.Basis.repr_self] at e'

omit [Fintype I] [LinearOrder I] in
include hb in
private theorem exists_opposite_bracket (i : I) (hi : α i ≠ 0) :
    ∃ x : g, (∀ Y : C.h, ⁅(Y : g), x⁆ = (-α i) Y • x) ∧ ⁅x, b i⁆ ≠ 0 := by
  obtain ⟨β, hβ⟩ := exists_root_of_nonzero_root_eigenvector C.h (α i) hi
    (b i) (b.ne_zero i) (hb i)
  obtain ⟨H, e, f, ht, heR, hfR⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (C.h.isNonZero_coe_root β)
  have hiR : b i ∈ rootSpace C.h (β.1 : C.h → ℂ) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro Y
    change ⁅(Y : g), b i⁆ = (β.1 : Module.Dual ℂ C.h) Y • b i
    rw [hβ, hb]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (IsKilling.finrank_rootSpace_eq_one β.1 (C.h.isNonZero_coe_root β))
    (x := ⟨e, heR⟩) (fun h ↦ ht.e_ne_zero (congrArg Subtype.val h)) ⟨b i, hiR⟩
  have hc' : c • e = b i := congrArg Subtype.val hc
  have hc0 : c ≠ 0 := fun hz ↦ b.ne_zero i (by simpa [hz] using hc'.symm)
  refine ⟨f, fun Y ↦ ?_, ?_⟩
  · have hh := IsKilling.lie_eq_smul_of_mem_rootSpace hfR Y
    change ⁅(Y : g), f⁆ = (-(β.1 : Module.Dual ℂ C.h)) Y • f at hh
    simpa only [hβ] using hh
  · have hf : ⁅f, e⁆ = -H := by rw [← lie_skew, ht.lie_e_f]
    rw [← hc', lie_smul, hf]
    exact smul_ne_zero hc0 (neg_ne_zero.mpr ht.h_ne_zero)

set_option maxHeartbeats 950000 in
/-- A two-sided ideal whose symbols vanish in degree zero for the root
variables has zero symbol space in that degree of the PBW filtration. -/
theorem pbwIdealSymbols_eq_bot_of_zero_cartanComponent (J : Ideal U) [J.IsTwoSided]
    (d : ℕ) (hzero : ∀ f ∈ pbwIdealSymbols b J d, ψ (C.cartanRootDegree α) 0 f = 0)
    (hWeight : ∀ i (Y : C.h), ⁅(Y : g), b i⁆ = α i Y • b i) :
    pbwIdealSymbols b J d = ⊥ := by
  classical
  let w := C.cartanRootDegree α
  have hw (i : I) : w i ≤ 1 := by
    simp only [w, cartanRootDegree]; split_ifs <;> omega
  have hwi (i : I) (h : w i = 1) : α i ≠ 0 := by
    intro he
    simp [w, cartanRootDegree, he] at h
  have hchoose (i : I) : ∃ x : g, (∀ Y : C.h, ⁅(Y : g), x⁆ = (-α i) Y • x) ∧
      (α i ≠ 0 → ⁅x, b i⁆ ≠ 0) := by
    by_cases hi : α i = 0
    · exact ⟨0, by simp, fun h ↦ (h hi).elim⟩
    · obtain ⟨x, hx, hne⟩ := C.exists_opposite_bracket b α hWeight i hi
      exact ⟨x, hx, fun _ ↦ hne⟩
  choose x hx hne using hchoose
  let D (i : I) := pbwAdjointDerivation b (x i)
  let A (i j : I) := ψ w 0 (pbwLinearSymbol b ⁅x i, b j⁆)
  let B (i j : I) := ψ w 1 (pbwLinearSymbol b ⁅x i, b j⁆)
  have hbr (i j : I) (Y : C.h) :
      ⁅(Y : g), ⁅x i, b j⁆⁆ = (α j - α i) Y • ⁅x i, b j⁆ := by
    rw [leibniz_lie, hx, hWeight, smul_lie, lie_smul, ← add_smul,
      LinearMap.sub_apply, LinearMap.neg_apply]
    congr 1
    ring
  apply eq_bot_of_stable_under_weight_lowering_derivations w hw _ hzero D A B
  · exact fun i _ f hf ↦ pbwAdjointDerivation_mem_idealSymbols b J (x i) hf
  · intro i j
    change MvPolynomial.mkDerivation ℂ (fun k ↦ pbwLinearSymbol b ⁅x i, b k⁆) (X j) = _
    rw [MvPolynomial.mkDerivation_X]
    exact (linearSymbol_weight_split b w hw _).symm
  · exact fun i j ↦ weightedHomogeneousComponent_isWeightedHomogeneous 0 _
  · exact fun i j ↦ weightedHomogeneousComponent_isWeightedHomogeneous 1 _
  · intro i hi
    change ψ (C.cartanRootDegree α) 0 (pbwLinearSymbol b ⁅x i, b i⁆) ≠ 0
    rw [C.weightZero_linearSymbol_of_weight b α hWeight _ _ (hbr i i), sub_self, if_pos rfl]
    exact linearSymbol_ne_zero b (hne i (hwi i hi))
  · intro i j hi _ hij
    change ψ (C.cartanRootDegree α) 0 (pbwLinearSymbol b ⁅x i, b j⁆) = 0
    have hin : α j - α i ≠ 0 := fun e ↦
      hij (C.eq_index_of_same_nonzero_weight b α hWeight i j (hwi i hi) (sub_eq_zero.mp e))
    rw [C.weightZero_linearSymbol_of_weight b α hWeight _ _ (hbr i j), if_neg hin]

end ClassicalFPP.PositiveCartan

