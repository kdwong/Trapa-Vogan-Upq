import ClassicalFPP.WeaklyGoodRealization

noncomputable section

open LieAlgebra
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

universe a u

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The ambient positive roots split into the positive Levi roots and the
roots of the nilradical for the adapted positive system. -/
theorem rho_eq_rhoL_add_rhoU : Q.C.rho = Q.rhoL + Q.rhoU := by
  classical
  let _ := Q.C.rootSystem.indexNeg
  let S := Finset.univ.filter (fun α : Q.C.h.root ↦ 0 < (α.1 Q.C.positiveElement).re)
  let L := Finset.univ.filter (fun α : Q.C.h.root ↦
    Q.C.rootBase.IsPos α ∧ (α.1 Q.grading).re = 0)
  let N := Finset.univ.filter (fun α : Q.C.h.root ↦ 0 < (α.1 Q.grading).re)
  have hN (α : Q.C.h.root) (hα : 0 < (α.1 Q.grading).re) : Q.C.rootBase.IsPos α := by
    by_contra hn
    have hneg := (RootPairing.Base.IsPos.neg_iff_not Q.C.rootBase α).mpr hn
    have h := Q.adapted (-α) hneg
    have hr : Q.C.rootSystem.root (-α) = -Q.C.rootSystem.root α :=
      Q.C.rootSystem.root_eq_neg_iff.mpr rfl
    change 0 ≤ (Q.C.rootSystem.root (-α) Q.grading).re at h
    rw [hr, LinearMap.neg_apply, Complex.neg_re] at h
    change 0 < (Q.C.rootSystem.root α Q.grading).re at hα
    linarith
  have hunion : L ∪ N = S := by
    ext α
    simp only [L, N, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ← Q.C.rootBase_isPos_iff]
    constructor
    · rintro (⟨ha, _⟩ | ha)
      · exact ha
      · exact hN α ha
    · intro ha
      rcases eq_or_lt_of_le (Q.adapted α ha) with hzero | hpos
      · exact Or.inl ⟨ha, hzero.symm⟩
      · exact Or.inr hpos
  have hd : Disjoint L N := Finset.disjoint_left.mpr fun α hL hN ↦ by
    have hz := (Finset.mem_filter.mp hL).2.2
    have hp := (Finset.mem_filter.mp hN).2
    exact (ne_of_gt hp) hz
  change (1 / 2 : ℂ) • ∑ α ∈ S, Q.C.rootSystem.root α =
    (1 / 2 : ℂ) • (∑ α ∈ L, Q.C.rootSystem.root α) +
    (1 / 2 : ℂ) • ∑ α ∈ N, Q.C.rootSystem.root α
  rw [← hunion, Finset.sum_union hd, smul_add]

/-- The Levi shift by the nilradical half-sum and the ambient Cartan shift
give the same Cartan functional. -/
theorem shiftedCartan_eq (ν : Module.Dual ℂ Q.C.h) :
    ν + Q.C.rho = (ν + Q.rhoU) + Q.rhoL := by
  rw [Q.rho_eq_rhoL_add_rhoU]
  abel

end ClassicalFPP.ProperThetaStableParabolic
