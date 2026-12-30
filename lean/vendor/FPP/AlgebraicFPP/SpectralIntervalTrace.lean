import AlgebraicFPP.SpectralExchangeTrace

/-! Strict positivity of the return coefficient of an interval. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

namespace Block

variable {ι : Type} [LinearOrder ι] {s : ℝ} {U : Finset ι} {a : ι}
  {D B : ι → Block}

theorem Absent.square_zero {A : Block} {f : ℝ[X]} (h : A.Absent s f) :
    A.square f = 0 := by
  obtain ⟨_,_,he⟩ := h
  simpa only [mul_one] using (he 1).2.2.1

/-- Pick a common polynomial for the whole interval. Only the
diagonal coefficient at the lowest block is required to be strictly
positive. The indices on $H$ are the source and target block. -/
theorem interval_trace (ha : a ∈ U) (hmin : ∀ i ∈ U, a ≤ i)
    (hd : (D a).Boundary s) (hu : ∀ i ∈ U, a < i → (D i).Above s)
    (hr : ∀ i ∈ U, B i = (D i).reduction (higherTrace B U i))
    (H : ι → ι → ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ)
    (he : ∀ i ∈ U, ∀ j ∈ U, i < j → Exchange (B i) (B j) (H i j))
    (hq : ∀ i ∈ U, ∀ f, H i i f f = (B i).square f) :
    ∃ f, 0 < H a a f f ∧ ∀ i ∈ U, ∀ j ∈ U, i ≤ j → 0 ≤ H i j f f := by
  let V := U.filter (fun j ↦ a < j)
  have hm : ∀ i ∈ V, ∃ E : Block, E.Above s ∧ B i = E.reduction (higherTrace B V i) := by
    intro i hi
    obtain ⟨hi',hai⟩ := mem_filter.mp hi
    have e : V.filter (fun j ↦ i < j) = U.filter (fun j ↦ i < j) := by
      ext j
      constructor
      · exact fun h ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
      intro h
      obtain ⟨hj,hij⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hai.trans hij⟩,hij⟩
    refine ⟨D i,hu i hi' hai,?_⟩
    rw [higherTrace,e]
    exact hr i hi'
  obtain ⟨f,hf,h⟩ := interval_polynomial V hd (hr a ha) hm
  have h₀ : 0 < H a a f f := by
    rw [hq a ha]
    simpa only [mul_one] using hf.2.2 1 (by simp)
  refine ⟨f,h₀,?_⟩
  intro i hi j hj hij
  rcases (hmin i hi).eq_or_lt with rfl|hai
  · rcases hij.eq_or_lt with rfl|hij
    · exact h₀.le
    exact (he _ hi _ hj hij).nonneg hf (h _ (mem_filter.mpr ⟨hj,hij⟩))
  have hi' := h i (mem_filter.mpr ⟨hi,hai⟩)
  rcases hij.eq_or_lt with rfl|hij
  · exact (hq i hi f).trans hi'.square_zero |>.ge
  exact ((he _ hi _ hj hij).zero hi' (h j (mem_filter.mpr ⟨hj,hai.trans hij⟩))).ge

end Block

end SpectralPolynomial

end ClassicalFPP
