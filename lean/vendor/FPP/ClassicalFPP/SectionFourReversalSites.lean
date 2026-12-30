import ClassicalFPP.SectionFourContents

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

/-- On each nontrivial pair of an involutive permutation, replace the
two signed sites `(a,b)` by `(-b,-a)`; fixed coordinates are unchanged.
The same formula is defined for every permutation. -/
def pairedSiteReversal (μ : Fin n → ℤ) (π : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun i ↦ if π i = i then μ i else -site μ (π i) - (n : ℤ) + 1 + 2 * i.val

theorem pairedSiteReversal_site (μ : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    site (pairedSiteReversal μ π) i =
      if π i = i then site μ i else -site μ (π i) := by
  simp only [site, pairedSiteReversal]
  split_ifs <;> omega

private theorem pairedSiteReversal_natAbs
    (μ : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (site (pairedSiteReversal μ π) i).natAbs = (site μ (π i)).natAbs := by
  rw [pairedSiteReversal_site]
  split_ifs with h
  · rw [h]
  · exact Int.natAbs_neg _

/-- A simultaneous reversal of paired signed sites preserves their
absolute multiset, including multiplicities and zero sites. -/
theorem pairedSiteReversal_absoluteSites (μ : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    absoluteSites (pairedSiteReversal μ π) = absoluteSites μ := by
  simp only [absoluteSites, pairedSiteReversal_natAbs]
  change Finset.univ.val.map ((fun i ↦ (site μ i).natAbs) ∘ π) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The signed content changes by the same signed permutation as the sites. -/
theorem pairedSiteReversal_signedContent
    (μ : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    signedContent (pairedSiteReversal μ π) i =
      if π i = i then signedContent μ i else -signedContent μ (π i) := by
  simp only [signedContent, pairedSiteReversal_absoluteSites, pairedSiteReversal_site]
  split_ifs with h
  · rfl
  · simp only [Int.sign_neg, Int.cast_neg, neg_mul, Int.natAbs_neg]

/-- Reversing pairs with opposite signed contents preserves the full
original content parameter, and consequently the original content Levi. -/
theorem pairedSiteReversal_signedContent_eq
    (μ : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i ≠ i → signedContent μ (π i) = -signedContent μ i) :
    signedContent (pairedSiteReversal μ π) = signedContent μ := by
  funext i
  rw [pairedSiteReversal_signedContent]
  split_ifs with h
  · rfl
  · rw [hπ i h, neg_neg]

end ClassicalFPP.SectionFour
