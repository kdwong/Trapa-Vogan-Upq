import ClassicalFPP.FirstLevel
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Algebra.QuadraticDiscriminant

noncomputable section

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Each summand of an exhaustive orthogonal family has nondegenerate restriction. -/
theorem isotypic_nondegenerate {ι : Type*} (S : ι → Submodule ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate) (hs : b.IsSymm)
    (hspan : (⨆ i, S i) = ⊤)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, b x y = 0) (i : ι) :
    (b.domRestrict₁₂ (S i) (S i)).Nondegenerate := by
  have hleft : (b.domRestrict₁₂ (S i) (S i)).SeparatingLeft := by
    intro x hx
    apply Subtype.ext
    apply hb.1 x.val
    have hker : (⨆ j, S j) ≤ LinearMap.ker (b x.val) := by
      refine iSup_le fun j y hy ↦ ?_
      by_cases hij : i = j
      · subst j
        exact hx ⟨y, hy⟩
      · exact horth i j hij x.val x.property y hy
    rw [hspan] at hker
    exact fun y ↦ hker Submodule.mem_top
  refine ⟨hleft, fun x hx ↦ hleft x fun y ↦ ?_⟩
  exact (hs.domRestrict (S i)).eq_iff.mpr (hx y)

/-- The sum of any selected members of an exhaustive orthogonal family is nondegenerate. -/
theorem orthogonal_sum_nondegenerate {ι : Type*} (S : ι → Submodule ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate) (hs : b.IsSymm)
    (hspan : (⨆ i, S i) = ⊤)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, b x y = 0) (I : Set ι) :
    let W := ⨆ i ∈ I, S i
    (b.domRestrict₁₂ W W).Nondegenerate := by
  classical
  let W := ⨆ i ∈ I, S i
  have hl : (b.domRestrict₁₂ W W).SeparatingLeft := by
    intro v hv
    apply Subtype.ext
    apply hb.1 v.val
    have hk : (⨆ i, S i) ≤ LinearMap.ker (b v.val) := by
      refine iSup_le fun j y hy ↦ ?_
      by_cases hj : j ∈ I
      · have hle : S j ≤ W := le_iSup_of_le j (le_iSup_of_le hj le_rfl)
        exact hv ⟨y, hle hy⟩
      · have hw : W ≤ LinearMap.ker (b.flip y) := by
          refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
          intro x hx
          exact horth i j (fun he ↦ hj (he ▸ hi)) x hx y hy
        exact hw v.property
    rw [hspan] at hk
    exact fun y ↦ hk Submodule.mem_top
  refine ⟨hl, fun v hv ↦ hl v fun w ↦ ?_⟩
  exact (hs.domRestrict W).eq_iff.mpr (hv w)

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The real symmetric form underlying a complex Hermitian form. -/
def hermitianRealPart (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y ↦ (b x y).re)
    (by intros; simp) (by
      intro c x y
      rw [← IsScalarTower.algebraMap_smul ℂ c x, map_smulₛₗ, LinearMap.smul_apply]
      simp)
    (by intros; simp) (by
      intro c x y
      rw [← IsScalarTower.algebraMap_smul ℂ c y, map_smul]
      simp)

@[simp] theorem hermitianRealPart_apply (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    hermitianRealPart b x y = (b x y).re := rfl

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
/-- A null vector of a nonnegative real symmetric form belongs to its radical. -/
theorem null_of_nonnegative (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (hp : ∀ v, 0 ≤ B v v) {v : V} (hv : B v v = 0) : ∀ w, B v w = 0 := by
  intro w
  have hd := discrim_le_zero (a := B w w) (b := 2 * B v w) (c := 0) (fun t : ℝ ↦ by
    have h := hp (v + t • w)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hv] at h
    have he : B w v = B v w := hs.eq w v
    rw [he] at h
    nlinarith)
  simp only [discrim, mul_zero, sub_zero] at hd
  nlinarith [sq_nonneg (B v w)]

/-- A nondegenerate nonnegative Hermitian form is positive definite. -/
theorem positive_of_nonnegative (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : b.Nondegenerate) (hp : ∀ v, 0 ≤ (b v v).re) :
    ∀ v, v ≠ 0 → 0 < (b v v).re := by
  intro v hv
  apply lt_of_le_of_ne (hp v)
  intro hz
  have hsym : (hermitianRealPart b).IsSymm := ⟨fun x y ↦ by
    simpa using congrArg Complex.re (hs.eq x y)⟩
  have he := null_of_nonnegative (hermitianRealPart b) hsym hp hz.symm
  apply hv
  apply hb.1 v
  intro w
  apply Complex.ext
  · exact he w
  · have h := he (Complex.I • w)
    simpa using h

/-- Failure of indefiniteness for a nondegenerate Hermitian form permits one real rescaling. -/
theorem positive_after_real_rescaling (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : b.Nondegenerate)
    (hi : ¬ IndefiniteOn b ⊤) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v, v ≠ 0 → 0 < (((c : ℂ) • b) v v).re := by
  by_cases hp : ∀ v, 0 ≤ (b v v).re
  · exact ⟨1, one_ne_zero, by simpa using positive_of_nonnegative b hs hb hp⟩
  · push Not at hp
    obtain ⟨w, hw⟩ := hp
    have hn : ∀ v, (b v v).re ≤ 0 := by
      intro v
      by_contra hv
      exact hi ⟨v, Submodule.mem_top, w, Submodule.mem_top, lt_of_not_ge hv, hw⟩
    have hs' : (-b).IsSymm := ⟨fun x y ↦ by simp [hs.eq x y]⟩
    have hb' : (-b).Nondegenerate := by
      constructor
      · intro v hv; exact hb.1 v fun w ↦ neg_eq_zero.mp (hv w)
      · intro v hv; exact hb.2 v fun w ↦ neg_eq_zero.mp (hv w)
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    simpa using positive_of_nonnegative (-b) hs' hb' (fun v ↦ by simpa using neg_nonneg.mpr (hn v))

/-- The same rescaling assertion on any subspace with nondegenerate restriction. -/
theorem positive_after_real_rescaling_on (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (S : Submodule ℂ V)
    (hb : (b.domRestrict₁₂ S S).Nondegenerate) (hi : ¬ IndefiniteOn b S) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v ∈ S, v ≠ 0 → 0 < (((c : ℂ) • b) v v).re := by
  obtain ⟨c, hc, hp⟩ := positive_after_real_rescaling (b.domRestrict₁₂ S S)
    (hs.domRestrict S) hb (by
      rintro ⟨v, _, w, _, hv, hw⟩
      exact hi ⟨v, v.property, w, w.property, hv, hw⟩)
  exact ⟨c, hc, fun v hv hn ↦ hp ⟨v, hv⟩ (by simpa using hn)⟩

end ClassicalFPP
