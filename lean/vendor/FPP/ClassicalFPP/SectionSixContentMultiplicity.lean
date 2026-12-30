import ClassicalFPP.SectionSixRetainedDatum

/-! Counting retained Cartan coordinates, with multiplicities. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix

/-- Two finite families with the same multiplicities can be put in
bijection so that all values agree. -/
theorem equiv_of_equal_sums {I J K : Type*} [Fintype I] [Fintype J] (c : I → K) (d : J → K)
    (h : ∀ f : K → ℕ, ∑ i, f (c i) = ∑ j, f (d j)) :
    ∃ e : I ≃ J, ∀ i, d (e i) = c i := by
  have hh (z : K) : Fintype.card {i // c i = z} = Fintype.card {j // d j = z} := by
    simpa [Fintype.card_subtype, Finset.sum_boole] using h (fun x ↦ if x = z then 1 else 0)
  let e (z : K) := Fintype.equivOfCardEq (hh z)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv d)), ?_⟩
  intro i
  exact (e (c i) ⟨i, rfl⟩).property

/-- Splitting a row of length n into an initial part and its tail,
enumerating the tail from the end. -/
theorem sum_prefix_reverse_tail {n p q : ℕ} (f : Fin n → ℕ) (g : Fin p → ℕ)
    (h : Fin q → ℕ) (he : p + q = n)
    (hp : ∀ i : Fin p, f ⟨i.val, by omega⟩ = g i)
    (hq : ∀ i : Fin q, f ⟨n - (i.val + 1), by omega⟩ = h i) :
    ∑ i, f i = (∑ i, g i) + ∑ i, h i := by
  let t : Fin p ⊕ Fin q → Fin n := Sum.elim (fun i ↦ ⟨i.val, by omega⟩)
    (fun i ↦ ⟨n - (i.val + 1), by omega⟩)
  have hinj : Function.Injective t := by
    rintro (i | i) (j | j) h
    all_goals have hv := congrArg Fin.val h; simp only [t, Sum.elim_inl, Sum.elim_inr] at hv
    · exact congrArg Sum.inl (Fin.ext hv)
    · omega
    · omega
    exact congrArg Sum.inr (Fin.ext (by omega))
  let e := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simp [he]⟩)
  have et : (∑ i, f i) = ∑ i, Sum.elim g h i := by
    symm
    apply Fintype.sum_equiv e
    rintro (i | i)
    · exact (hp i).symm
    exact (hq i).symm
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using et

/-- Positions in the large row are counted from the end. The first w
positions are used by zero tails, then the matched and unmatched positions
form complementary subsets. -/
theorem sum_first_positions {u w k m : ℕ} (hw : w + k + m = u)
    (r : Fin k → ℕ) (hi : Function.Injective r)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ u - w)
    (E : Fin m ≃o ↥(Finset.Icc 1 (u - w) \ Finset.univ.image r))
    (f : Fin u → ℕ) (g : ℕ → ℕ) (hf : ∀ i, f i = g (u - (i.val + 1))) :
    (∑ i, f i) = (∑ i : Fin w, g i.val) +
      ((∑ i, g (w + r i - 1)) + ∑ j, g (w + (E j).val - 1)) := by
  have he (j : Fin m) : 1 ≤ (E j).val ∧ (E j).val ≤ u - w :=
    Finset.mem_Icc.mp (Finset.mem_sdiff.mp (E j).property).1
  have hne (i : Fin k) (j : Fin m) : r i ≠ (E j).val :=
    fun h ↦ (Finset.mem_sdiff.mp (E j).property).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  let t : Fin w ⊕ (Fin k ⊕ Fin m) → Fin u := Sum.elim
    (fun i ↦ ⟨u - (i.val + 1), by omega⟩)
    (Sum.elim (fun i ↦ ⟨u - (w + r i), by have := hr i; omega⟩)
      (fun j ↦ ⟨u - (w + (E j).val), by have := he j; omega⟩))
  have hinj : Function.Injective t := by
    rintro (i | (i | i)) (j | (j | j)) h
    all_goals have hv := congrArg Fin.val h; simp only [t, Sum.elim_inl, Sum.elim_inr] at hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := hr j; omega
    · have := he j; omega
    · have := hr i; omega
    · have := hr i; have := hr j
      exact congrArg Sum.inr (congrArg Sum.inl (hi (by omega)))
    · have := hr i; have := he j; exact (hne i j (by omega)).elim
    · have := he i; omega
    · have := he i; have := hr j; exact (hne j i (by omega)).elim
    have := he i; have := he j
    exact congrArg Sum.inr (congrArg Sum.inr (E.injective (Subtype.ext (by omega))))
  let e := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simp [← add_assoc, hw]⟩)
  have et : (∑ i, f i) = ∑ i, f (t i) :=
    (Fintype.sum_equiv e (fun i ↦ f (t i)) f fun _ ↦ rfl).symm
  rw [et, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hf, t, Sum.elim_inl, Sum.elim_inr]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_))
  · intro i _
    exact congrArg g (by omega)
  · intro i _
    have := hr i
    exact congrArg g (by omega)
  intro j _
  have := he j
  exact congrArg g (by omega)

end ClassicalFPP.SectionSix
