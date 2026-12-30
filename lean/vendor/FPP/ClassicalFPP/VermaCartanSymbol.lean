import ClassicalFPP.LowestWeightVermaKernel
import ClassicalFPP.PBWAdjointSymbol

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups MvPolynomial
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (C : PositiveCartan g)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The Borel subalgebra containing the positive root spaces. -/
abbrev positiveBorel := nonnegativeRootSubalgebra C.h C.positiveElement

local notation "b" => C.positiveBorel
local notation "n" => C.negativeNilradical
local notation "P" => MvPolynomial (I ⊕ₗ J) ℂ

theorem positiveBorel_isCompl_negative : IsCompl (b).toSubmodule (n).toSubmodule := by
  simpa only [neg_neg] using
    (isCompl_positive_nonpositive_rootSubalgebra C.h (-C.positiveElement)).symm

/-- The ordered basis obtained by placing a basis of the positive Borel
before a basis of the negative nilradical. -/
def positiveBorelPBWBasis (bp : Module.Basis I ℂ b) (bn : Module.Basis J ℂ n) :
    Module.Basis (I ⊕ₗ J) ℂ g :=
  ((bp.prod bn).map (Submodule.prodEquivOfIsCompl (b).toSubmodule (n).toSubmodule
    C.positiveBorel_isCompl_negative)).reindex toLex

@[simp] theorem positiveBorelPBWBasis_inl (bp : Module.Basis I ℂ b) (bn : Module.Basis J ℂ n)
    (i : I) : C.positiveBorelPBWBasis bp bn (Sum.inlₗ i) = (bp i : g) := by
  simp only [positiveBorelPBWBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply,
    ofLex_toLex, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]

@[simp] theorem positiveBorelPBWBasis_inr (bp : Module.Basis I ℂ b) (bn : Module.Basis J ℂ n)
    (j : J) : C.positiveBorelPBWBasis bp bn (Sum.inrₗ j) = (bn j : g) := by
  simp only [positiveBorelPBWBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply,
    ofLex_toLex, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]

private def joinedExponents (a : I →₀ ℕ) (c : J →₀ ℕ) : (I ⊕ₗ J) →₀ ℕ :=
  a.mapDomain Sum.inlₗ + c.mapDomain Sum.inrₗ

private theorem joinedExponents_inr (a : I →₀ ℕ) (c : J →₀ ℕ) (j : J) :
    joinedExponents a c (Sum.inrₗ j) = c j := by
  classical
  rw [joinedExponents, Finsupp.add_apply,
    Finsupp.mapDomain_of_notMem_range a _ (by simp), zero_add]
  exact Finsupp.mapDomain_apply (f := Sum.inrₗ (α := I))
    (toLex.injective.comp Sum.inr_injective) c j

variable [LinearOrder I] [LinearOrder J]

private theorem positiveBorelPBWBasis_apply (bp : Module.Basis I ℂ b)
    (bn : Module.Basis J ℂ n) (a : I →₀ ℕ) (c : J →₀ ℕ) :
    (C.positiveBorelPBWBasis bp bn).pbwBasis (joinedExponents a c) =
      inc (b).incl (bp.pbwBasis a) * inc (n).incl (bn.pbwBasis c) := by
  have hleft : ∀ x ∈ a.toMultiset.map Sum.inlₗ,
      ∀ y ∈ c.toMultiset.map (Sum.inrₗ (α := I)), x ≤ y := by
    simp only [Multiset.mem_map]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
    exact Sum.Lex.inl_le_inr i j
  have hsort : (joinedExponents a c).toMultiset.sort (· ≤ ·) =
      (a.toMultiset.sort (· ≤ ·)).map Sum.inlₗ ++
        (c.toMultiset.sort (· ≤ ·)).map Sum.inrₗ := by
    rw [joinedExponents, Finsupp.toMultiset_add, ← Finsupp.toMultiset_map, ← Finsupp.toMultiset_map,
      Multiset.sort_add _ hleft,
      Multiset.map_sort Sum.inlₗ a.toMultiset (fun i j : I ↦ i ≤ j)
        (fun i j : I ⊕ₗ J ↦ i ≤ j) (fun _ _ _ _ ↦ Sum.Lex.inl_le_inl_iff.symm),
      Multiset.map_sort Sum.inrₗ c.toMultiset (fun i j : J ↦ i ≤ j)
        (fun i j : I ⊕ₗ J ↦ i ≤ j) (fun _ _ _ _ ↦ Sum.Lex.inr_le_inr_iff.symm)]
  rw [(C.positiveBorelPBWBasis bp bn).pbwBasis_apply, bp.pbwBasis_apply, bn.pbwBasis_apply,
    map_pbwMonomial, map_pbwMonomial, hsort, pbwMonomial_append]
  simp only [pbwMonomial_def, List.map_map, Function.comp_def, positiveBorelPBWBasis_inl,
    positiveBorelPBWBasis_inr, LieSubalgebra.coe_incl]

private theorem negativeAugmentation_pbwBasis (bn : Module.Basis J ℂ n)
    (c : J →₀ ℕ) (hc : c ≠ 0) : C.negativeAugmentation (bn.pbwBasis c) = 0 := by
  have hne : (c.toMultiset.sort (· ≤ ·)) ≠ [] := by
    intro h
    have h' : c.toMultiset.card = 0 := by
      simpa only [Multiset.length_sort, List.length_nil] using (congrArg List.length h)
    exact hc ((Finsupp.degree_eq_zero_iff c).mp (by rwa [Finsupp.card_toMultiset_eq_degree] at h'))
  rw [Module.Basis.pbwBasis_apply]
  cases e : c.toMultiset.sort (· ≤ ·) with
  | nil => exact (hne e).elim
  | cons i l =>
    rw [pbwMonomial_cons, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
      LieHom.zero_apply, zero_mul]

private theorem weightedCartanEval_mul (bp : Module.Basis I ℂ b) (bn : Module.Basis J ℂ n)
    (w : (I ⊕ₗ J) → ℕ) (hw : ∀ j, w (Sum.inrₗ j) = 1)
    (a : U b) (c : U n) :
    let T := (weightedHomogeneousComponent w 0).comp (C.positiveBorelPBWBasis bp bn).pbwEval
    T (inc (b).incl a * inc (n).incl c) = C.negativeAugmentation c • T (inc (b).incl a) := by
  classical
  let T : U g →ₗ[ℂ] P :=
    (weightedHomogeneousComponent w 0).comp (C.positiveBorelPBWBasis bp bn).pbwEval
  let M := LieSubalgebra.mulEquiv b n C.positiveBorel_isCompl_negative
  let Q : U b ⊗[ℂ] U n →ₗ[ℂ] U b :=
    (TensorProduct.rid ℂ (U b)).toLinearMap.comp
      (TensorProduct.map LinearMap.id C.negativeAugmentation.toLinearMap)
  have e : T.comp M.toLinearMap = (T.comp (inc (b).incl).toLinearMap).comp Q := by
    apply (bp.pbwBasis.tensorProduct bn.pbwBasis).ext
    rintro ⟨a, c⟩
    simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Q, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, map_smul]
    change T (LieSubalgebra.mulEquiv b n C.positiveBorel_isCompl_negative
      (bp.pbwBasis a ⊗ₜ[ℂ] bn.pbwBasis c)) = _
    rw [LieSubalgebra.mulEquiv_tmul]
    by_cases hc : c = 0
    · subst c
      simp
    · have hne : ∃ j, c j ≠ 0 := by
        by_contra! h
        apply hc
        ext j
        exact h j
      obtain ⟨j, hj⟩ := hne
      have he : joinedExponents a c (Sum.inrₗ j) ≠ 0 := by
        rwa [joinedExponents_inr]
      have hwt : Finsupp.weight w (joinedExponents a c) ≠ 0 := by
        have hle := Finsupp.le_weight_of_ne_zero' w he
        rw [hw j] at hle
        omega
      rw [C.negativeAugmentation_pbwBasis bn c hc, zero_smul,
        ← C.positiveBorelPBWBasis_apply bp bn a c]
      change weightedHomogeneousComponent w 0
        ((C.positiveBorelPBWBasis bp bn).pbwEval
          ((C.positiveBorelPBWBasis bp bn).pbwBasis (joinedExponents a c))) = 0
      rw [Module.Basis.pbwEval_pbwBasis]
      exact (isWeightedHomogeneous_monomial w _ 1 rfl).weightedHomogeneousComponent_ne _
        (Ne.symm hwt)
  change T (inc (b).incl a * inc (n).incl c) =
    C.negativeAugmentation c • T (inc (b).incl a)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieSubalgebra.mulEquiv_tmul, Q,
    TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
    map_smul, M] using DFunLike.congr_fun e (a ⊗ₜ[ℂ] c)

set_option maxHeartbeats 850000 in
private theorem weightedCartanEval_zero (bp : Module.Basis I ℂ b) (bn : Module.Basis J ℂ n)
    (w : (I ⊕ₗ J) → ℕ) (hw : ∀ j, w (Sum.inrₗ j) = 1)
    {u : U g} (hu : u ∈ C.negativeNilradicalLeftIdeal) :
    weightedHomogeneousComponent w 0 ((C.positiveBorelPBWBasis bp bn).pbwEval u) = 0 := by
  let T : U g →ₗ[ℂ] P :=
    (weightedHomogeneousComponent w 0).comp (C.positiveBorelPBWBasis bp bn).pbwEval
  have gzero (v : U g) (x : n) : T (v * ι (x : g)) = 0 := by
    let M := LieSubalgebra.mulEquiv b n C.positiveBorel_isCompl_negative
    let R := T.comp ((LinearMap.mulRight ℂ (ι (x : g))).comp M.toLinearMap)
    obtain ⟨z, rfl⟩ := M.surjective v
    change R z = 0
    suffices hR : R = 0 by rw [hR, LinearMap.zero_apply]
    apply TensorProduct.ext'
    intro a c
    change T ((M (a ⊗ₜ[ℂ] c)) * ι (x : g)) = 0
    have hin : inc (n).incl (ι x) = ι (x : g) :=
      TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ (n).incl x
    have h := C.weightedCartanEval_mul bp bn w hw a (c * ι x)
    change T (inc (b).incl a * inc (n).incl (c * ι x)) =
      C.negativeAugmentation (c * ι x) • T (inc (b).incl a) at h
    rw [LieSubalgebra.mulEquiv_tmul, mul_assoc, ← hin, ← map_mul, h, map_mul,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.zero_apply, mul_zero, zero_smul]
  have hz : ∀ v : U g, T (v * u) = 0 := by
    change u ∈ Submodule.span (U g) (Set.range fun x : n ↦ ι (x : g)) at hu
    induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨x, rfl⟩ := h
      exact fun v ↦ gzero v x
    | zero => intro v; simp
    | add u v _ _ hu hv => intro r; simp [mul_add, hu, hv]
    | smul r u _ hu =>
      intro v
      change T (v * (r * u)) = 0
      rw [← mul_assoc, hu]
  exact (by simpa only [one_mul] using hz 1 : T u = 0)

/-- Symbols of the negative left ideal have zero weight-zero component
whenever every negative basis vector is assigned weight one. -/
theorem weightedCartanComponent_pbwSymbol_eq_zero (bp : Module.Basis I ℂ b)
    (bn : Module.Basis J ℂ n) (w : (I ⊕ₗ J) → ℕ)
    (hw : ∀ j, w (Sum.inrₗ j) = 1) {u : U g} (hu : u ∈ C.negativeNilradicalLeftIdeal)
    (d : ℕ) : weightedHomogeneousComponent w 0
      (pbwSymbol (C.positiveBorelPBWBasis bp bn) d u) = 0 := by
  classical
  have h := C.weightedCartanEval_zero bp bn w hw hu
  apply MvPolynomial.ext
  intro a
  have ha := congrArg (coeff a) h
  rw [coeff_weightedHomogeneousComponent, coeff_zero] at ha
  simp only [pbwSymbol, LinearMap.comp_apply, coeff_weightedHomogeneousComponent,
    coeff_homogeneousComponent, coeff_zero]
  split_ifs at * <;> (first | assumption | rfl)

end ClassicalFPP.PositiveCartan

