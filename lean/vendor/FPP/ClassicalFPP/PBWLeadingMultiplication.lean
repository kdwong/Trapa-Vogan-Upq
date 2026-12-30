import SharedGK.Modules.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

noncomputable section

namespace ClassicalFPP

open TauCeti.UniversalEnvelopingAlgebra

variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LinearOrder I]

/-- The ordered PBW monomial of a linearly indexed family. -/
abbrev orderedPBWMonomial (e : I → L) (a : I →₀ ℕ) : UniversalEnvelopingAlgebra R L :=
  pbwMonomial R L e (a.toMultiset.sort (· ≤ ·))

/-- Products of ordered monomials add their exponent vectors to leading order. -/
theorem orderedPBWMonomial_mul_leading (e : I → L) (a c : I →₀ ℕ) :
    orderedPBWMonomial (R := R) e a * orderedPBWMonomial (R := R) e c -
      orderedPBWMonomial (R := R) e (a + c) ∈
        pbwFiltrationPrevious R L (a.toMultiset.card + c.toMultiset.card) := by
  let l := a.toMultiset.sort (· ≤ ·)
  let k := c.toMultiset.sort (· ≤ ·)
  let t := (a + c).toMultiset.sort (· ≤ ·)
  have hperm : (l ++ k).Perm t := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add]
    simp only [l, k, t, Multiset.sort_eq, Finsupp.toMultiset_add]
  have h := pbwMonomial_sub_pbwMonomial_mem_pbwFiltrationPrevious_of_perm R L e hperm
  have hlen : (l ++ k).length = a.toMultiset.card + c.toMultiset.card := by
    simp only [List.length_append, l, k, Multiset.length_sort]
  rw [pbwMonomial_append, hlen] at h
  exact h

/-- Right multiplication by one generator raises its exponent in the leading term. -/
theorem orderedPBWMonomial_mul_generator_leading (e : I → L) (a : I →₀ ℕ) (i : I) :
    orderedPBWMonomial (R := R) e a * UniversalEnvelopingAlgebra.ι R (e i) -
      orderedPBWMonomial (R := R) e (a + Finsupp.single i 1) ∈ pbwFiltration R L a.toMultiset.card := by
  have h := orderedPBWMonomial_mul_leading (R := R) e a (Finsupp.single i 1)
  have hsingle : orderedPBWMonomial (R := R) e (Finsupp.single i 1) =
      UniversalEnvelopingAlgebra.ι R (e i) := by
    simp only [orderedPBWMonomial, Finsupp.toMultiset_single, one_nsmul, Multiset.sort_singleton,
      pbwMonomial_cons, pbwMonomial_nil, mul_one]
  simpa only [hsingle, Finsupp.toMultiset_single, one_nsmul, Multiset.card_singleton,
    pbwFiltrationPrevious_succ] using h

/-- Multiplication of PBW basis elements adds their exponent vectors to leading order. -/
theorem pbwBasis_mul_leading (b : Module.Basis I R L) (a c : I →₀ ℕ) :
    b.pbwBasis a * b.pbwBasis c - b.pbwBasis (a + c) ∈
      pbwFiltrationPrevious R L (a.toMultiset.card + c.toMultiset.card) := by
  simpa only [b.pbwBasis_apply] using orderedPBWMonomial_mul_leading (R := R) b a c

theorem pbwBasis_mul_generator_leading (b : Module.Basis I R L) (a : I →₀ ℕ) (i : I) :
    b.pbwBasis a * UniversalEnvelopingAlgebra.ι R (b i) - b.pbwBasis (a + Finsupp.single i 1) ∈
      pbwFiltration R L a.toMultiset.card := by
  simpa only [b.pbwBasis_apply] using orderedPBWMonomial_mul_generator_leading (R := R) b a i

end ClassicalFPP
