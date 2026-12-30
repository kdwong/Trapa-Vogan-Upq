import ClassicalFPP.SectionFourSignedWeightRoots
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-! The full type-C Weyl action preserves the multiset of squared parameter coordinates. -/

noncomputable section
open Module
open scoped Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {I V N J : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N] [Finite J]

/-- Squared complex parameter coordinates, retaining every multiplicity. -/
def symplecticCoordinateSquares (e : Basis I ℂ V) (x : V) : Multiset ℂ :=
  Finset.univ.val.map (fun i ↦ (e.repr x i) ^ 2)

private theorem coordinateSquares_signed (e : Basis I ℂ V) (b : I → Bool) (x : V) :
    symplecticCoordinateSquares (signedSymplecticWeightBasis e b) x =
      symplecticCoordinateSquares e x := by
  unfold symplecticCoordinateSquares
  congr 1
  funext i
  cases hb : b i <;> simp [signedSymplecticWeightBasis, Basis.repr_unitsSMul, hb]

variable (P : RootPairing J ℂ V N) [P.IsRootSystem]
  (e : Basis I ℂ V) (he : Set.range P.root = symplecticCoordinateRoots e)

include he

theorem reflection_difference_coordinates (α : J) (i j : I) (hij : i ≠ j)
    (hα : P.root α = e i - e j) (x : V) (k : I) :
    e.repr (P.reflection α x) k = e.repr x (Equiv.swap i j k) := by
  rw [P.reflection_apply, complex_symplectic_difference_corootFunctional P e he α i j hij hα, hα]
  simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    LinearMap.sub_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp_all [Equiv.swap_apply_def, eq_comm] <;> ring

theorem reflection_long_coordinates (α : J) (i : I)
    (hα : P.root α = 2 • e i) (x : V) (k : I) :
    e.repr (P.reflection α x) k = if k = i then -e.repr x k else e.repr x k := by
  rw [P.reflection_apply, complex_symplectic_long_corootFunctional P e he α i hα, hα]
  simp only [map_sub, map_nsmul, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.nsmul_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, nsmul_eq_mul]
  by_cases hki : k = i <;> simp_all <;> ring

private theorem coordinateSquares_difference (α : J) (i j : I) (hij : i ≠ j)
    (hα : P.root α = e i - e j) (x : V) :
    symplecticCoordinateSquares e (P.reflection α x) = symplecticCoordinateSquares e x := by
  unfold symplecticCoordinateSquares
  simp_rw [reflection_difference_coordinates P e he α i j hij hα]
  change Multiset.map ((fun k ↦ e.repr x k ^ 2) ∘ Equiv.swap i j) Finset.univ.val = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

private theorem coordinateSquares_long (α : J) (i : I)
    (hα : P.root α = 2 • e i) (x : V) :
    symplecticCoordinateSquares e (P.reflection α x) = symplecticCoordinateSquares e x := by
  unfold symplecticCoordinateSquares
  congr 1
  funext k
  rw [reflection_long_coordinates P e he α i hα]
  split_ifs <;> simp

private theorem coordinateSquares_signed_difference (α : J) (b : I → Bool)
    (i j : I) (hij : i ≠ j)
    (hα : P.root α = signedSymplecticWeightBasis e b i - signedSymplecticWeightBasis e b j)
    (x : V) :
    symplecticCoordinateSquares e (P.reflection α x) = symplecticCoordinateSquares e x := by
  rw [← coordinateSquares_signed e b (P.reflection α x), ← coordinateSquares_signed e b x]
  exact coordinateSquares_difference P (signedSymplecticWeightBasis e b)
    (he.trans (symplecticCoordinateRoots_signedWeightBasis e b).symm) α i j hij hα x

/-- Every actual type-C root reflection preserves the entire squared
coordinate multiset; no signed-permutation hypothesis is imposed. -/
theorem symplecticCoordinateSquares_reflection (α : J) (x : V) :
    symplecticCoordinateSquares e (P.reflection α x) = symplecticCoordinateSquares e x := by
  obtain ⟨p, q, hpq, hα⟩ := he ▸ Set.mem_range_self α
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      exact coordinateSquares_difference P e he α i j
        (fun hij ↦ hpq (congrArg Sum.inl hij)) hα x
    | inr j =>
      by_cases hij : i = j
      · subst j
        apply coordinateSquares_long P e he α i ?_ x
        simpa [signedCoordinateVector, two_smul] using hα
      · apply coordinateSquares_signed_difference P e he α (fun k ↦ decide (k = j)) i j hij ?_ x
        simpa [signedSymplecticWeightBasis_apply, hij, signedCoordinateVector] using hα
  | inr i =>
    cases q with
    | inl j =>
      by_cases hij : i = j
      · subst j
        let b : I → Bool := fun k ↦ decide (k = i)
        rw [← coordinateSquares_signed e b (P.reflection α x), ← coordinateSquares_signed e b x]
        apply coordinateSquares_long P (signedSymplecticWeightBasis e b)
          (he.trans (symplecticCoordinateRoots_signedWeightBasis e b).symm) α i ?_ x
        simpa [b, signedSymplecticWeightBasis_apply, signedCoordinateVector, two_smul,
          sub_eq_add_neg] using hα
      · apply coordinateSquares_signed_difference P e he α (fun k ↦ decide (k = i)) i j hij ?_ x
        simpa [signedSymplecticWeightBasis_apply, hij, Ne.symm hij, signedCoordinateVector] using hα
    | inr j =>
      apply coordinateSquares_difference P e he α j i
        (fun hji ↦ hpq (congrArg Sum.inr hji.symm)) ?_ x
      simpa [signedCoordinateVector, sub_eq_add_neg, add_comm] using hα

/-- The genuine type-C Weyl group preserves squared parameter coordinates. -/
theorem symplecticCoordinateSquares_weyl (w : P.weylGroup) (x : V) :
    symplecticCoordinateSquares e (RootPairing.Equiv.weightEquiv P P w.val x) =
      symplecticCoordinateSquares e x := by
  change symplecticCoordinateSquares e (w • x) = _
  revert x
  obtain ⟨w, hw⟩ := w
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    intro x
    exact symplecticCoordinateSquares_reflection P e he i x
  | one => intro x; rfl
  | mul g h hg hh ihg ihh =>
    intro x
    rw [← Submonoid.mk_mul_mk _ _ _ hg hh, mul_smul, ihg, ihh]

end ClassicalFPP.SectionFour
