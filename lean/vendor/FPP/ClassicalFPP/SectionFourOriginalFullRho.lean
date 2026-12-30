import ClassicalFPP.SectionFourOriginalFullRootSet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

/-- Ordered type C positive roots: equal indices represent the long
positive root; distinct indices allow the sum and the difference. -/
abbrev OrderedPositiveCRoot (n : ℕ) :=
  {a : Fin n × Fin n × Bool // a.1 ≤ a.2.1 ∧ (a.1 = a.2.1 → a.2.2 = true)}

private def orderedRootCoefficient {n : ℕ} (a : OrderedPositiveCRoot n) (k : Fin n) : ℂ :=
  (if k = a.val.1 then 1 else 0) +
    if a.val.2.2 then (if k = a.val.2.1 then 1 else 0)
      else -(if k = a.val.2.1 then 1 else 0)

private theorem orderedRootCoefficient_first_ne_zero {n : ℕ} (a : OrderedPositiveCRoot n) :
    orderedRootCoefficient a a.val.1 ≠ 0 := by
  by_cases he : a.val.1 = a.val.2.1
  · have hp := a.property.2 he
    norm_num [orderedRootCoefficient, he, hp]
  · simp [orderedRootCoefficient, he]

private theorem orderedRootCoefficient_first_le {n : ℕ} (a b : OrderedPositiveCRoot n)
    (he : ∀ k, orderedRootCoefficient a k = orderedRootCoefficient b k) :
    a.val.1 ≤ b.val.1 := by
  by_contra hn
  have hba : b.val.1 < a.val.1 := lt_of_not_ge hn
  have hbj : b.val.1 < a.val.2.1 := lt_of_lt_of_le hba a.property.1
  have h := he b.val.1
  have hz : orderedRootCoefficient a b.val.1 = 0 := by
    simp [orderedRootCoefficient, ne_of_lt hba, ne_of_lt hbj]
  exact orderedRootCoefficient_first_ne_zero b (h.symm.trans hz)

private theorem orderedRootCoefficient_injective (n : ℕ) :
    Function.Injective (fun a : OrderedPositiveCRoot n ↦ orderedRootCoefficient a) := by
  intro a b he
  have hfirst : a.val.1 = b.val.1 := le_antisymm
    (orderedRootCoefficient_first_le a b (congrFun he))
    (orderedRootCoefficient_first_le b a (fun k ↦ (congrFun he k).symm))
  have hsecond : a.val.2.1 = b.val.2.1 := by
    by_contra hn
    have h := congrFun he a.val.2.1
    change orderedRootCoefficient a a.val.2.1 = orderedRootCoefficient b a.val.2.1 at h
    by_cases ha : a.val.1 = a.val.2.1
    · have hplus := a.property.2 ha
      have hbi : b.val.1 = a.val.2.1 := hfirst.symm.trans ha
      have hbj : b.val.1 ≠ b.val.2.1 := by
        intro hb
        exact hn (hbi.symm.trans hb)
      have hleft : orderedRootCoefficient a a.val.2.1 = 2 := by
        norm_num [orderedRootCoefficient, ha, hplus]
      have hright : orderedRootCoefficient b a.val.2.1 = 1 := by
        simp [orderedRootCoefficient, ← hbi, hbj]
      rw [hleft, hright] at h
      norm_num at h
    · have hji : a.val.2.1 ≠ a.val.1 := Ne.symm ha
      have hjb : a.val.2.1 ≠ b.val.1 := by simpa only [← hfirst] using hji
      cases hp : a.val.2.2 <;>
        simp [orderedRootCoefficient, hji, hjb, hn, hp] at h
  have hplus : a.val.2.2 = b.val.2.2 := by
    have h := congrFun he a.val.2.1
    cases ha : a.val.2.2 <;> cases hb : b.val.2.2 <;>
      simp_all [orderedRootCoefficient] <;> norm_num at h
  apply Subtype.ext
  exact Prod.ext hfirst (Prod.ext hsecond hplus)

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱
local notation "ζ" => originalNativeFullCartanCoordinates n

def originalFullCoordinate (i : Fin n) : W :=
  (LinearMap.proj i).comp (ζ).toLinearMap

def originalOrderedPositiveRoot (a : OrderedPositiveCRoot n) : W :=
  originalFullCoordinate n a.val.1 +
    if a.val.2.2 then originalFullCoordinate n a.val.2.1
      else -originalFullCoordinate n a.val.2.1

private theorem ordered_root_unit_evaluation (a : OrderedPositiveCRoot n) (k : Fin n) :
    originalOrderedPositiveRoot n a ((ζ).symm (Pi.single k 1)) =
      orderedRootCoefficient a k := by
  cases hp : a.val.2.2 <;>
    simp [originalOrderedPositiveRoot, originalFullCoordinate, orderedRootCoefficient,
      hp, Pi.single_apply, eq_comm]

theorem originalOrderedPositiveRoot_injective :
    Function.Injective (originalOrderedPositiveRoot n) := by
  intro a b he
  apply orderedRootCoefficient_injective n
  funext k
  have h := LinearMap.congr_fun he ((ζ).symm (Pi.single k 1))
  simpa only [ordered_root_unit_evaluation] using h

private theorem ordered_root_exists (a : OrderedPositiveCRoot n) :
    ∃ α : (𝔱).root, α.1.toLinear = originalOrderedPositiveRoot n a := by
  cases hp : a.val.2.2 with
  | false =>
    have hij : a.val.1 ≠ a.val.2.1 := by
      intro he
      have ht := a.property.2 he
      rw [hp] at ht
      cases ht
    obtain ⟨α, hα⟩ := exists_originalNativeFull_root_of_pair n
      (Sum.inl a.val.1) (Sum.inl a.val.2.1) (by simpa using hij)
    refine ⟨α, hα.trans ?_⟩
    ext H
    simp [originalFullRootFunctional, originalOrderedPositiveRoot, originalFullCoordinate,
      nativeSignedDiagonal, hp, sub_eq_add_neg]
  | true =>
    obtain ⟨α, hα⟩ := exists_originalNativeFull_root_of_pair n
      (Sum.inl a.val.1) (Sum.inr a.val.2.1) (by simp)
    refine ⟨α, hα.trans ?_⟩
    ext H
    simp [originalFullRootFunctional, originalOrderedPositiveRoot, originalFullCoordinate,
      nativeSignedDiagonal, hp]

theorem originalOrderedPositiveRoot_positive (b : Fin n → ℝ) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < b i) (a : OrderedPositiveCRoot n) :
    0 < (originalOrderedPositiveRoot n a (originalNativeFullCartanParameter n b)).re := by
  have hval :
      (originalOrderedPositiveRoot n a (originalNativeFullCartanParameter n b)).re =
        b a.val.1 + if a.val.2.2 then b a.val.2.1 else -b a.val.2.1 := by
    cases hp : a.val.2.2 <;>
      simp [originalOrderedPositiveRoot, originalFullCoordinate, hp,
        originalNativeFullCartanCoordinates_parameter]
  rw [hval]
  cases hp : a.val.2.2 with
  | false =>
    have hne : a.val.1 ≠ a.val.2.1 := by
      intro he
      have ht := a.property.2 he
      rw [hp] at ht
      cases ht
    have hij : a.val.1 < a.val.2.1 := lt_of_le_of_ne a.property.1 hne
    simpa only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] using sub_pos.mpr (hb hij)
  | true =>
    simpa only [↓reduceIte] using add_pos (hpos a.val.1) (hpos a.val.2.1)

theorem exists_ordered_positive_root (b : Fin n → ℝ) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < b i) (α : (𝔱).root)
    (hα : 0 < (α.1 (originalNativeFullCartanParameter n b)).re) :
    ∃ a : OrderedPositiveCRoot n, α.1.toLinear = originalOrderedPositiveRoot n a := by
  obtain ⟨p, q, hpq, he⟩ := originalNativeFull_root_coordinates n α
  have hv := he (originalNativeFullCartanParameter n b)
  rw [originalNativeFullCartanCoordinates_parameter] at hv
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      have hij : i < j := by
        by_contra hn
        have hji := hb.antitone (le_of_not_gt hn)
        have hvre := congrArg Complex.re hv
        simp only [nativeSignedDiagonal, Sum.elim_inl, Complex.sub_re, Complex.ofReal_re] at hvre
        linarith
      refine ⟨⟨(i, j, false), le_of_lt hij, fun hij' ↦ (ne_of_lt hij hij').elim⟩, ?_⟩
      ext H
      simpa [originalOrderedPositiveRoot, originalFullCoordinate, nativeSignedDiagonal,
        sub_eq_add_neg] using he H
    | inr j =>
      by_cases hij : i ≤ j
      · refine ⟨⟨(i, j, true), hij, fun _ ↦ rfl⟩, ?_⟩
        ext H
        simpa [originalOrderedPositiveRoot, originalFullCoordinate, nativeSignedDiagonal,
          sub_eq_add_neg] using he H
      · refine ⟨⟨(j, i, true), le_of_lt (lt_of_not_ge hij), fun _ ↦ rfl⟩, ?_⟩
        ext H
        simpa [originalOrderedPositiveRoot, originalFullCoordinate, nativeSignedDiagonal,
          sub_eq_add_neg, add_comm] using he H
  | inr i =>
    cases q with
    | inl j =>
      have hi := hpos i
      have hj := hpos j
      have hvre := congrArg Complex.re hv
      simp only [nativeSignedDiagonal, Sum.elim_inl, Sum.elim_inr, Complex.sub_re,
        Complex.neg_re, Complex.ofReal_re] at hvre
      exfalso
      linarith
    | inr j =>
      have hji : j < i := by
        by_contra hn
        have hij := hb.antitone (le_of_not_gt hn)
        have hvre := congrArg Complex.re hv
        simp only [nativeSignedDiagonal, Sum.elim_inr, Complex.sub_re,
          Complex.neg_re, Complex.ofReal_re] at hvre
        linarith
      refine ⟨⟨(j, i, false), le_of_lt hji, fun hji' ↦ (ne_of_lt hji hji').elim⟩, ?_⟩
      ext H
      have h := he H
      simp only [nativeSignedDiagonal, Sum.elim_inr] at h
      simpa [originalOrderedPositiveRoot, originalFullCoordinate, sub_eq_add_neg,
        add_comm] using h

abbrev OriginalPositiveFullRoot (b : Fin n → ℝ) :=
  {α : (𝔱).root // 0 < (α.1 (originalNativeFullCartanParameter n b)).re}

private def orderedPositiveFullRootMap (b : Fin n → ℝ) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < b i) (a : OrderedPositiveCRoot n) :
    OriginalPositiveFullRoot n b := by
  let α := (ordered_root_exists n a).choose
  have he : α.1.toLinear = originalOrderedPositiveRoot n a := (ordered_root_exists n a).choose_spec
  refine ⟨α, ?_⟩
  have hv := LinearMap.congr_fun he (originalNativeFullCartanParameter n b)
  exact hv.symm ▸ originalOrderedPositiveRoot_positive n b hb hpos a

private theorem orderedPositiveFullRootMap_functional (b : Fin n → ℝ) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < b i) (a : OrderedPositiveCRoot n) :
    (orderedPositiveFullRootMap n b hb hpos a).val.1.toLinear =
      originalOrderedPositiveRoot n a :=
  (ordered_root_exists n a).choose_spec

private theorem orderedPositiveFullRootMap_bijective (b : Fin n → ℝ)
    (hb : StrictAnti b) (hpos : ∀ i, 0 < b i) :
    Function.Bijective (orderedPositiveFullRootMap n b hb hpos) := by
  constructor
  · intro a d he
    apply originalOrderedPositiveRoot_injective n
    have hf := congrArg (fun α : OriginalPositiveFullRoot n b ↦ α.val.1.toLinear) he
    exact (orderedPositiveFullRootMap_functional n b hb hpos a).symm.trans
      (hf.trans (orderedPositiveFullRootMap_functional n b hb hpos d))
  · intro α
    obtain ⟨a, ha⟩ := exists_ordered_positive_root n b hb hpos α.val α.property
    refine ⟨a, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Weight.ext
    intro H
    exact LinearMap.congr_fun
      ((orderedPositiveFullRootMap_functional n b hb hpos a).trans ha.symm) H

/-- Each actual positive full root occurs exactly once in the ordered
type C indexing, including the long roots. -/
def originalOrderedPositiveRootEquiv (b : Fin n → ℝ) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < b i) :
    OrderedPositiveCRoot n ≃ OriginalPositiveFullRoot n b :=
  Equiv.ofBijective (orderedPositiveFullRootMap n b hb hpos)
    (orderedPositiveFullRootMap_bijective n b hb hpos)

private theorem ordered_root_coefficient_sum (k : Fin n) :
    (∑ a : OrderedPositiveCRoot n, orderedRootCoefficient a k) =
      (2 : ℂ) * ((n : ℂ) - k.val) := by
  classical
  let f (a : Fin n × Fin n × Bool) : ℂ :=
    (if k = a.1 then 1 else 0) +
      if a.2.2 then (if k = a.2.1 then 1 else 0) else -(if k = a.2.1 then 1 else 0)
  have hs :
      (∑ a : OrderedPositiveCRoot n, orderedRootCoefficient a k) =
      ∑ a ∈ Finset.univ.filter
        (fun a : Fin n × Fin n × Bool ↦ a.1 ≤ a.2.1 ∧ (a.1 = a.2.1 → a.2.2 = true)), f a :=
    (Finset.sum_subtype _ (by simp) f).symm
  have hbool (i j : Fin n) :
      (∑ s : Bool, if i ≤ j ∧ (i = j → s = true) then
        ((if k = i then 1 else 0) +
          if s then (if k = j then 1 else 0) else -(if k = j then 1 else 0) : ℂ) else 0) =
      if i ≤ j then (2 : ℂ) * (if k = i then 1 else 0) else 0 := by
    rw [Fintype.sum_bool]
    by_cases hij : i ≤ j
    · by_cases he : i = j
      · subst j
        simp [hij]
        split_ifs <;> ring
      · simp [hij, he]
        split_ifs <;> ring
    · simp [hij]
  have hterm (i j : Fin n) :
      (if i ≤ j then (2 : ℂ) * (if k = i then 1 else 0) else 0) =
        if i = k then (if k ≤ j then 2 else 0) else 0 := by
    by_cases hi : i = k
    · subst i
      simp
    · simp [hi, Ne.symm hi]
  rw [hs, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ s : Bool,
    if i ≤ j ∧ (i = j → s = true) then
      ((if k = i then 1 else 0) +
        if s then (if k = j then 1 else 0) else -(if k = j then 1 else 0) : ℂ) else 0) = _
  simp_rw [hbool, hterm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hI : (Finset.univ.filter (fun j : Fin n ↦ k ≤ j)) = Finset.Ici k := by
    ext j
    simp
  have hsum : (∑ j : Fin n, if k ≤ j then (2 : ℂ) else 0) =
      ((n - k.val : ℕ) : ℂ) * 2 := by
    rw [← Finset.sum_filter, hI]
    simp [Fin.card_Ici, nsmul_eq_mul]
  rw [hsum, Nat.cast_sub (le_of_lt k.isLt)]
  ring

private theorem ordered_root_evaluation (a : OrderedPositiveCRoot n) (H : 𝔱) :
    originalOrderedPositiveRoot n a H =
      ∑ k : Fin n, orderedRootCoefficient a k * (ζ) H k := by
  classical
  cases hp : a.val.2.2 <;>
    simp [originalOrderedPositiveRoot, originalFullCoordinate, orderedRootCoefficient, hp,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul,
      Finset.sum_neg_distrib, eq_comm]

theorem originalOrderedPositiveRoot_half_sum :
    (1 / 2 : ℂ) • (∑ a : OrderedPositiveCRoot n, originalOrderedPositiveRoot n a) =
      ∑ i : Fin n, ((n : ℂ) - i.val) • originalFullCoordinate n i := by
  classical
  ext H
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  simp_rw [ordered_root_evaluation]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ordered_root_coefficient_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (1 / 2 : ℂ) * (2 * ((n : ℂ) - i.val) * (ζ) H i) =
    ((n : ℂ) - i.val) * (ζ) H i
  ring

/-- The half-sum uses the actual full roots, not their possibly repeated
matrix positions. -/
def originalNativeFullRho (b : Fin n → ℝ) : W := by
  classical
  exact (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : (𝔱).root ↦ 0 < (α.1 (originalNativeFullCartanParameter n b)).re), α.1.toLinear

/-- The actual full half-sum in a positive ordered native chamber is
rho=(n,n-1,...,1). -/
theorem originalNativeFullRho_ordered (b : Fin n → ℝ) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < b i) :
    originalNativeFullRho n b =
      ∑ i : Fin n, ((n : ℂ) - i.val) • originalFullCoordinate n i := by
  classical
  have hs :
      (∑ α ∈ Finset.univ.filter
        (fun α : (𝔱).root ↦ 0 < (α.1 (originalNativeFullCartanParameter n b)).re), α.1.toLinear) =
      ∑ α : OriginalPositiveFullRoot n b, α.val.1.toLinear :=
    Finset.sum_subtype _ (by simp) _
  have he : (∑ a : OrderedPositiveCRoot n, originalOrderedPositiveRoot n a) =
      ∑ α : OriginalPositiveFullRoot n b, α.val.1.toLinear := by
    apply Fintype.sum_equiv (originalOrderedPositiveRootEquiv n b hb hpos)
    intro a
    exact (orderedPositiveFullRootMap_functional n b hb hpos a).symm
  change (1 / 2 : ℂ) • _ = _
  rw [hs, ← he]
  exact originalOrderedPositiveRoot_half_sum n

theorem originalNativeFullRho_eq_positiveCartan_rho (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    originalNativeFullRho n b = (originalNativeFullPositiveCartan n b hb).rho := rfl

end ClassicalFPP.SectionFour
