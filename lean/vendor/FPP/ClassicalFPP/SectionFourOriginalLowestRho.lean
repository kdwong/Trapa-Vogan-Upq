import ClassicalFPP.SectionFourOriginalSignedRho
import ClassicalFPP.SectionFourOriginalLowestCartan
import Mathlib.Data.Finset.Sort

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem regular_coordinate_ne_zero {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (i : Fin n) :
    b i ≠ 0 := by
  intro hz
  have he : nativeSignedDiagonal (fun i ↦ (b i : ℂ)) (Sum.inl i) =
      nativeSignedDiagonal (fun i ↦ (b i : ℂ)) (Sum.inr i) := by
    simp [nativeSignedDiagonal, hz]
  have hi := hb he
  cases hi

private theorem regular_absolute_injective {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    Function.Injective (fun i ↦ |b i|) := by
  intro i j he
  rcases abs_eq_abs.mp he with hp | hn
  · have hc : nativeSignedDiagonal (fun i ↦ (b i : ℂ)) (Sum.inl i) =
        nativeSignedDiagonal (fun i ↦ (b i : ℂ)) (Sum.inl j) := by
      simpa [nativeSignedDiagonal] using congrArg Complex.ofReal hp
    exact Sum.inl.inj (hb hc)
  · have hc : nativeSignedDiagonal (fun i ↦ (b i : ℂ)) (Sum.inl i) =
        nativeSignedDiagonal (fun i ↦ (b i : ℂ)) (Sum.inr j) := by
      simpa [nativeSignedDiagonal] using congrArg Complex.ofReal hn
    have hi := hb hc
    cases hi

private theorem exists_absolute_order {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (fun i ↦ |b i|)) :
    ∃ σ : Equiv.Perm (Fin n), StrictAnti (fun i ↦ |b (σ i)|) := by
  classical
  let f : Fin n ↪ OrderDual ℝ := ⟨fun i ↦ OrderDual.toDual (|b i| : ℝ), hb⟩
  let s : Finset (OrderDual ℝ) := Finset.univ.map f
  have hs : s.card = n := by simp [s]
  let e : Fin n ≃ {x : OrderDual ℝ // x ∈ s} :=
    Equiv.ofBijective
      (fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      (by
        constructor
        · intro i j he
          exact f.injective (congrArg Subtype.val he)
        · intro x
          obtain ⟨i, _, hi⟩ := Finset.mem_map.mp x.property
          exact ⟨i, Subtype.ext hi⟩)
  let σ : Equiv.Perm (Fin n) := (s.orderIsoOfFin hs).toEquiv.trans e.symm
  have hv (i : Fin n) : |b (σ i)| = OrderDual.ofDual ((s.orderIsoOfFin hs) i).val := by
    have he := congrArg (fun x : {x : OrderDual ℝ // x ∈ s} ↦ OrderDual.ofDual x.val)
      (e.apply_symm_apply ((s.orderIsoOfFin hs) i))
    exact he
  refine ⟨σ, ?_⟩
  intro i j hij
  have he := (s.orderIsoOfFin hs).strictMono hij
  change OrderDual.ofDual ((s.orderIsoOfFin hs) j).val <
    OrderDual.ofDual ((s.orderIsoOfFin hs) i).val at he
  simpa only [← hv i, ← hv j] using he

/-- The absolute ordering of a regular original diagonal vector. -/
def originalRegularAbsoluteOrder {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    Equiv.Perm (Fin n) :=
  (exists_absolute_order b (regular_absolute_injective b hb)).choose

theorem originalRegularAbsoluteOrder_strictAnti {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    StrictAnti (fun i ↦ |b (originalRegularAbsoluteOrder b hb i)|) :=
  (exists_absolute_order b (regular_absolute_injective b hb)).choose_spec

def originalRegularPositiveSigns {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (i : Fin n) : Bool :=
  decide (0 < b (originalRegularAbsoluteOrder b hb i))

theorem originalRegularSignedChange_absolute {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (i : Fin n) :
    signedRealCoordinateChange (originalRegularAbsoluteOrder b hb)
      (originalRegularPositiveSigns b hb) b i =
        |b (originalRegularAbsoluteOrder b hb i)| := by
  by_cases hi : 0 < b (originalRegularAbsoluteOrder b hb i)
  · simp [signedRealCoordinateChange, originalRegularPositiveSigns, hi, abs_of_pos hi]
  · simp [signedRealCoordinateChange, originalRegularPositiveSigns, hi,
      abs_of_nonpos (le_of_not_gt hi)]

theorem originalRegularSignedChange_strictAnti {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    StrictAnti (signedRealCoordinateChange (originalRegularAbsoluteOrder b hb)
      (originalRegularPositiveSigns b hb) b) := by
  have he : signedRealCoordinateChange (originalRegularAbsoluteOrder b hb)
      (originalRegularPositiveSigns b hb) b =
        fun i ↦ |b (originalRegularAbsoluteOrder b hb i)| :=
    funext (originalRegularSignedChange_absolute b hb)
  rw [he]
  exact originalRegularAbsoluteOrder_strictAnti b hb

theorem originalRegularSignedChange_positive {n : ℕ} (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (i : Fin n) :
    0 < signedRealCoordinateChange (originalRegularAbsoluteOrder b hb)
      (originalRegularPositiveSigns b hb) b i := by
  rw [originalRegularSignedChange_absolute]
  exact abs_pos.mpr (regular_coordinate_ne_zero b hb _)

theorem signedRealCoordinateChange_sq_dist {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) (v w : Fin n → ℝ) :
    (∑ i : Fin n, (signedRealCoordinateChange σ ε v i -
      signedRealCoordinateChange σ ε w i) ^ 2) = ∑ i : Fin n, (v i - w i) ^ 2 := by
  classical
  calc
    _ = ∑ i : Fin n, (v (σ i) - w (σ i)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      cases he : ε i <;> simp [signedRealCoordinateChange, he] <;> ring
    _ = _ := Equiv.sum_comp σ (fun i ↦ (v i - w i) ^ 2)

theorem originalLowestPositiveVector_positive_iff {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) :
    0 < originalLowestPositiveVector μ i ↔ 0 ≤ site μ i := by
  have ht := originalLowestPerturbation_bounds n i
  constructor
  · intro hb
    by_contra hn
    have hi : site μ i ≤ -1 := by omega
    have hir : (site μ i : ℝ) ≤ -1 := by exact_mod_cast hi
    change 0 < (site μ i : ℝ) + originalLowestPerturbation n i at hb
    linarith
  · intro hi
    have hir : (0 : ℝ) ≤ site μ i := by exact_mod_cast hi
    change 0 < (site μ i : ℝ) + originalLowestPerturbation n i
    linarith

private theorem lowest_absolute_perturbation_bounds {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) :
    ((site μ i).natAbs : ℝ) - 1 / 2 < |originalLowestPositiveVector μ i| ∧
      |originalLowestPositiveVector μ i| < ((site μ i).natAbs : ℝ) + 1 / 2 := by
  have ht := originalLowestPerturbation_bounds n i
  have hn : ((site μ i).natAbs : ℝ) = |(site μ i : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hn]
  by_cases hi : 0 ≤ site μ i
  · have hir : (0 : ℝ) ≤ site μ i := by exact_mod_cast hi
    have hb := (originalLowestPositiveVector_positive_iff μ i).mpr hi
    rw [abs_of_nonneg hir, abs_of_pos hb]
    change (site μ i : ℝ) - 1 / 2 <
      (site μ i : ℝ) + originalLowestPerturbation n i ∧
      (site μ i : ℝ) + originalLowestPerturbation n i < (site μ i : ℝ) + 1 / 2
    constructor <;> linarith
  · have hi' : site μ i ≤ -1 := by omega
    have hir : (site μ i : ℝ) ≤ -1 := by exact_mod_cast hi'
    have hb : originalLowestPositiveVector μ i < 0 := by
      change (site μ i : ℝ) + originalLowestPerturbation n i < 0
      linarith
    rw [abs_of_neg (by linarith : (site μ i : ℝ) < 0), abs_of_neg hb]
    change -(site μ i : ℝ) - 1 / 2 <
      -((site μ i : ℝ) + originalLowestPerturbation n i) ∧
      -((site μ i : ℝ) + originalLowestPerturbation n i) < -(site μ i : ℝ) + 1 / 2
    constructor <;> linarith

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

/-- The actual full half-sum for every regular original real diagonal
vector, including vectors with negative coordinates. -/
theorem originalNativeFullRho_regular (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    originalNativeFullRho n b = ∑ i : Fin n, ((n : ℂ) - i.val) •
      (if originalRegularPositiveSigns b hb i then
        originalFullCoordinate n (originalRegularAbsoluteOrder b hb i)
      else -originalFullCoordinate n (originalRegularAbsoluteOrder b hb i)) :=
  originalNativeFullRho_signed_ordered n _ _ b
    (originalRegularSignedChange_strictAnti b hb) (originalRegularSignedChange_positive b hb)

abbrev originalLowestAbsoluteOrder (μ : Fin n → ℤ) (hμ : Antitone μ) :=
  originalRegularAbsoluteOrder (originalLowestPositiveVector μ)
    (originalLowestPositiveVector_signed_injective μ hμ)

abbrev originalLowestPositiveSigns (μ : Fin n → ℤ) (hμ : Antitone μ) :=
  originalRegularPositiveSigns (originalLowestPositiveVector μ)
    (originalLowestPositiveVector_signed_injective μ hμ)

/-- The absolute ordering selected by the regular perturbed vector also
orders the original integral sites, with their repetitions retained. -/
theorem originalLowestAbsoluteOrder_sites_antitone (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Antitone (fun i ↦ (site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs) := by
  intro i j hij
  have horder := (originalRegularAbsoluteOrder_strictAnti (originalLowestPositiveVector μ)
    (originalLowestPositiveVector_signed_injective μ hμ)).antitone hij
  have hi := lowest_absolute_perturbation_bounds μ (originalLowestAbsoluteOrder n μ hμ i)
  have hj := lowest_absolute_perturbation_bounds μ (originalLowestAbsoluteOrder n μ hμ j)
  by_contra hn
  change ¬ (site μ (originalLowestAbsoluteOrder n μ hμ j)).natAbs ≤
    (site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs at hn
  have hgap : (site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs + 1 ≤
      (site μ (originalLowestAbsoluteOrder n μ hμ j)).natAbs := by omega
  have hr : ((site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs : ℝ) + 1 ≤
      ((site μ (originalLowestAbsoluteOrder n μ hμ j)).natAbs : ℝ) := by exact_mod_cast hgap
  change |originalLowestPositiveVector μ (originalLowestAbsoluteOrder n μ hμ j)| ≤
    |originalLowestPositiveVector μ (originalLowestAbsoluteOrder n μ hμ i)| at horder
  linarith

theorem originalLowestSignedChange_sites_absolute (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin n) :
    signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
      (originalLowestPositiveSigns n μ hμ) (fun j ↦ (site μ j : ℝ)) i =
        ((site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs : ℝ) := by
  have hn : ((site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs : ℝ) =
      |(site μ (originalLowestAbsoluteOrder n μ hμ i) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hn]
  by_cases hi : 0 ≤ site μ (originalLowestAbsoluteOrder n μ hμ i)
  · have hb := (originalLowestPositiveVector_positive_iff μ _).mpr hi
    have hir : (0 : ℝ) ≤ site μ (originalLowestAbsoluteOrder n μ hμ i) := by exact_mod_cast hi
    simp [signedRealCoordinateChange, originalLowestPositiveSigns,
      originalRegularPositiveSigns, hb, abs_of_nonneg hir]
  · have hb : ¬ 0 < originalLowestPositiveVector μ (originalLowestAbsoluteOrder n μ hμ i) :=
      fun h ↦ hi ((originalLowestPositiveVector_positive_iff μ _).mp h)
    have hir : (site μ (originalLowestAbsoluteOrder n μ hμ i) : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hi)
    simp [signedRealCoordinateChange, originalLowestPositiveSigns,
      originalRegularPositiveSigns, hb, abs_of_neg hir]

/-- The full half-sum belongs to the actual positive system selected by
the original lowest weight, without an extra chamber hypothesis. -/
theorem originalLowestPositiveCartan_rho (μ : Fin n → ℤ) (hμ : Antitone μ) :
    (originalLowestPositiveCartan n μ hμ).rho =
      ∑ i : Fin n, ((n : ℂ) - i.val) •
        (if originalLowestPositiveSigns n μ hμ i then
          originalFullCoordinate n (originalLowestAbsoluteOrder n μ hμ i)
        else -originalFullCoordinate n (originalLowestAbsoluteOrder n μ hμ i)) := by
  change originalNativeFullRho n (originalLowestPositiveVector μ) = _
  exact originalNativeFullRho_regular n _ (originalLowestPositiveVector_signed_injective μ hμ)

end ClassicalFPP.SectionFour
