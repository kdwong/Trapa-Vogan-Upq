import ClassicalFPP.ParabolicCompactDegree
import ClassicalFPP.ParabolicLeviReductive

noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem spectralPart_comap_of_retraction
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ V) (U : Module.End ℂ W) (i : V →ₗ[ℂ] W) (r : W →ₗ[ℂ] V)
    (hri : ∀ x, r (i x) = x)
    (hi : ∀ z x, x ∈ T.eigenspace z → i x ∈ U.eigenspace z)
    (hr : ∀ z x, x ∈ U.eigenspace z → r x ∈ T.eigenspace z) (S : Set ℂ) :
    (⨆ z ∈ S, U.eigenspace z).comap i = ⨆ z ∈ S, T.eigenspace z := by
  apply le_antisymm
  · intro x hx
    change i x ∈ ⨆ z ∈ S, U.eigenspace z at hx
    have h : r (i x) ∈ ⨆ z ∈ S, T.eigenspace z := by
      generalize i x = y at hx ⊢
      induction hx using Submodule.iSup_induction' with
      | zero => simpa only [map_zero] using (Submodule.zero_mem (⨆ z ∈ S, T.eigenspace z))
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | mem z y hy =>
        by_cases hz : z ∈ S
        · exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz
            (hr z y (by simpa only [iSup_pos hz] using hy)))
        · have hy0 : y = 0 := by simpa only [iSup_neg hz, Submodule.mem_bot] using hy
          simpa only [hy0, map_zero] using (Submodule.zero_mem (⨆ z ∈ S, T.eigenspace z))
    simpa only [hri] using h
  · refine iSup₂_le fun z hz x hx ↦ ?_
    exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz (hi z x hx))

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The ORIGINAL parabolic grading element, regarded as an element of the compact Lie algebra. -/
def compactGradingElement : P.k :=
  ⟨Q.grading, by
    obtain ⟨T, hT⟩ := Q.imaginary_compact
    change (Q.grading : 𝔤) ∈ P.kReal.toSubmodule.baseChange ℂ
    rw [hT]
    exact Submodule.tmul_mem_baseChange_of_mem Complex.I T.property⟩

/-- The restriction of the ORIGINAL adjoint grading to the compact Lie algebra. -/
abbrev compactGradingAction : Module.End ℂ P.k :=
  LieAlgebra.ad ℂ P.k Q.compactGradingElement

theorem compactGradingEigenspace_eq_comap (z : ℂ) :
    Q.compactGradingAction.eigenspace z =
      (Q.gradingAction.eigenspace z).comap P.k.incl.toLinearMap := by
  ext x
  simp only [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    exact congrArg (fun y : P.k ↦ (y : 𝔤)) h
  · intro h
    exact Subtype.ext h

/-- The ORIGINAL grading parts restrict to exactly the compact grading parts. -/
theorem compactGradingPart_eq_comap (S : Set ℂ) :
    (⨆ z ∈ S, Q.compactGradingAction.eigenspace z) =
      (Q.gradingPart S).comap P.k.incl.toLinearMap := by
  obtain ⟨r, hri, hr⟩ := Q.exists_compactGradingRetraction
  exact (spectralPart_comap_of_retraction Q.compactGradingAction Q.gradingAction
    P.k.incl.toLinearMap r hri
    (fun z _ hx ↦ (Q.compactGradingEigenspace_eq_comap z).le hx)
    (fun z x hx ↦ (Q.compactGradingEigenspace_eq_comap z).ge (hr z x hx)) S).symm

theorem compactRadicalSubspace_eq_gradingPart :
    Q.compactRadicalSubspace = ⨆ z ∈ {z : ℂ | 0 < z.re}, Q.compactGradingAction.eigenspace z := by
  change Q.u.toSubmodule.comap P.k.incl.toLinearMap = _
  rw [Q.radical_eq_gradingPart, ← Q.compactGradingPart_eq_comap]

theorem compactOppositeRadicalSubspace_eq_gradingPart :
    Q.compactOppositeRadicalSubspace = ⨆ z ∈ {z : ℂ | z.re < 0}, Q.compactGradingAction.eigenspace z := by
  change Q.oppositeRadical.toSubmodule.comap P.k.incl.toLinearMap = _
  rw [Q.oppositeRadical_eq_gradingPart, ← Q.compactGradingPart_eq_comap]

theorem compactLeviSubspace_eq_gradingPart :
    Q.compactLeviSubspace = ⨆ z ∈ {z : ℂ | z.re = 0}, Q.compactGradingAction.eigenspace z := by
  change Q.l.toSubmodule.comap P.k.incl.toLinearMap = _
  rw [Q.levi_eq_gradingPart, ← Q.compactGradingPart_eq_comap]

theorem compactLevi_grading_lie_eq_zero (X : P.k) (hX : X ∈ Q.l.comap P.k.incl) :
    ⁅Q.compactGradingElement, X⁆ = 0 := by
  exact Subtype.ext (Q.mem_levi_iff_grading_lie_eq_zero.mp hX)

/-- The prescribed compact parabolic and opposite radical span the compact Lie algebra. -/
theorem compactParabolic_sup_opposite_eq_top :
    (Q.oppositeRadical.comap P.k.incl).toSubmodule ⊔ (Q.q.comap P.k.incl).toSubmodule = ⊤ := by
  have hL : Q.compactLeviSubspace ≤ (Q.q.comap P.k.incl).toSubmodule :=
    Submodule.comap_mono Q.levi_le_parabolic
  have hU : Q.compactRadicalSubspace ≤ (Q.q.comap P.k.incl).toSubmodule :=
    Submodule.comap_mono Q.radical_le_parabolic
  apply top_unique
  rw [← Q.compactLeviRadicalDecomposition.2.sup_eq_top]
  exact sup_le (hL.trans le_sup_right) (sup_le (hU.trans le_sup_right) le_sup_left)

/-- The prescribed compact parabolic consists of the compact Levi and positive grading directions. -/
theorem compactParabolic_le_levi_sup_positiveGrading :
    (Q.q.comap P.k.incl).toSubmodule ≤ (Q.l.comap P.k.incl).toSubmodule ⊔
      ⨆ z ∈ {z : ℂ | 0 < z.re}, Q.compactGradingAction.eigenspace z := by
  have hq : Q.q.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.u.toSubmodule := by
    intro x hx
    let X : Q.q := ⟨x, hx⟩
    let A := Q.projection X
    let N := X - LieSubalgebra.inclusion Q.levi_le_parabolic A
    have hN : (N : 𝔤) ∈ Q.u := Q.projection_kernel N |>.mp (by
      change Q.projection (X - LieSubalgebra.inclusion Q.levi_le_parabolic A) = 0
      rw [map_sub, Q.projection_levis]
      exact sub_self A)
    exact Submodule.mem_sup.mpr ⟨A, A.property, N, hN, by change (A : 𝔤) + (x - A) = x; abel⟩
  have he : Q.l.toSubmodule ⊔ Q.u.toSubmodule =
      Q.gradingPart ({z : ℂ | z.re = 0} ∪ {z : ℂ | 0 < z.re}) := by
    rw [Q.levi_eq_gradingPart, Q.radical_eq_gradingPart]
    simp only [gradingPart, iSup_union]
  have h := Submodule.comap_mono (hq.trans_eq he) (f := P.k.incl.toLinearMap)
  rw [← Q.compactGradingPart_eq_comap, iSup_union, ← Q.compactLeviSubspace_eq_gradingPart] at h
  exact h

end ClassicalFPP.ProperThetaStableParabolic
