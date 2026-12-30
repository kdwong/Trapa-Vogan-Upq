import ClassicalFPP.OppositeInducedLeviPieces
import ClassicalFPP.ParabolicRadicalOrbit
import Mathlib.Algebra.Module.Submodule.Union

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

private theorem radicalWordWeight_root_multiplicities
    (roots : List Q.RadicalRoot) (hne : roots ≠ []) :
    ∃ n : Q.C.h.root → ℕ,
      (∀ β, n β ≠ 0 → 0 < (Q.C.rootSystem.root β Q.grading).re) ∧
      (∃ β, n β ≠ 0) ∧
      Q.radicalWordWeight roots = ∑ β : Q.C.h.root, (n β : ℂ) • Q.C.rootSystem.root β := by
  classical
  let s : Multiset Q.C.h.root := ↑(roots.map Subtype.val)
  let n (β : Q.C.h.root) := s.count β
  refine ⟨n, ?_, ?_, ?_⟩
  · intro β hβ
    have hms : β ∈ s := (Multiset.count_pos.mp (Nat.pos_of_ne_zero hβ))
    change β ∈ roots.map Subtype.val at hms
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hms
    exact α.property
  · cases roots with
    | nil => exact (hne rfl).elim
    | cons a l =>
      refine ⟨a.val, (Nat.pos_iff_ne_zero.mp (Multiset.count_pos.mpr ?_))⟩
      change a.val ∈ (a :: l).map Subtype.val
      simp
  · have hsum := Finset.sum_multiset_map_count s Q.C.rootSystem.root
    have hlist : (s.map Q.C.rootSystem.root).sum = Q.radicalWordWeight roots := by
      simp [s, radicalWordWeight, List.map_map]
      rfl
    rw [← hlist, hsum]
    simp only [n, Nat.cast_smul_eq_nsmul]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro β _ hβ
    have hz : s.count β = 0 := Multiset.count_eq_zero_of_notMem (fun h ↦ hβ (Multiset.mem_toFinset.mpr h))
    rw [hz, zero_nsmul]

/-- A single ambient central element separates the inducing character on the
weakly good deformation from the character shifted by any of finitely many
nonempty nilradical words. -/
theorem exists_centralElement_distinguishes_radicalWordWeights
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (t : ℝ) (ht : 0 ≤ t) {I : Type*} [Finite I]
    (roots : I → List Q.RadicalRoot) (hne : ∀ i, roots i ≠ []) :
    let μ := (lam + (t : ℂ) • Q.rhoU) + Q.rhoU
    ∃ z : Q.C.Center, ∀ i, Q.C.centralCharacter μ z ≠
      Q.C.centralCharacter (μ + Q.radicalWordWeight (roots i)) z := by
  dsimp only
  let μ := (lam + (t : ℂ) • Q.rhoU) + Q.rhoU
  let χ := Q.C.centralCharacter μ
  let ψ (i : I) := Q.C.centralCharacter (μ + Q.radicalWordWeight (roots i))
  have h (i : I) : χ ≠ ψ i := by
    obtain ⟨n, hn, hnn, he⟩ := Q.radicalWordWeight_root_multiplicities (roots i) (hne i)
    intro e
    change Q.C.centralCharacter μ = Q.C.centralCharacter (μ + Q.radicalWordWeight (roots i)) at e
    rw [he] at e
    exact Q.centralCharacter_add_radicalRootSum_ne lam hgood t ht n hn hnn e.symm
  let f (i : I) : Module.Dual ℂ Q.C.Center := χ.toLinearMap - (ψ i).toLinearMap
  have hf (i : I) : ∃ z, f i z ≠ 0 := by
    by_contra he
    simp only [not_exists, not_not] at he
    apply h i
    apply AlgHom.ext
    intro z
    exact sub_eq_zero.mp (he z)
  obtain ⟨z, hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
  exact ⟨z, fun i ↦ sub_ne_zero.mp (hz i)⟩

end ClassicalFPP.ProperThetaStableParabolic
