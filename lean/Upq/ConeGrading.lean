import Upq.ConeSequence

/-! # The graded lines and their transition coefficients -/

noncomputable section
open Module Finsupp
namespace Upq.Angular
variable {d : ℕ} {b : ℤ} {t : ℝ} {u : ℕ → ℕ → ℂ}

namespace Solution

/-- One line for each allowed harmonic bidegree. -/
abbrev Degree (d : ℕ) := {α : ℕ × ℕ // allowed d α.1 α.2}

private def diag (d : ℕ) (u : ℕ → ℕ → ℂ) : End ℂ (Degree d →₀ ℂ) :=
  Finsupp.lsum ℂ fun j ↦ u j.val.1 j.val.2 • Finsupp.lsingle j

private theorem diag_apply (u : ℕ → ℕ → ℂ) (k : Degree d) (x : ℂ) :
    diag d u (single k x) = u k.val.1 k.val.2 • single k x := by
  rw [diag,Finsupp.lsum_single,LinearMap.smul_apply,lsingle_apply]

private def move (i j : Degree d) (c : ℂ) : End ℂ (Degree d →₀ ℂ) :=
  c • ((lsingle j).comp (lapply i))

private theorem edge (i j : Degree d) {r : ℝ}
    (he : ((r+t : ℝ) : ℂ) * u j.val.1 j.val.2 = ((r-t : ℝ) : ℂ) * u i.val.1 i.val.2) :
    HarmonicTransition (diag d u) (single i 1) (single j 1) r t := by
  let A := move i j ((r+t : ℝ) : ℂ)
  let B := move i j ((r-t : ℝ) : ℂ)
  have h : (diag d u).comp A = B.comp (diag d u) := by
    apply Finsupp.lhom_ext
    intro k x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,diag_apply,map_smul]
    by_cases hk : k = i
    · subst k
      simp only [A,B,move,LinearMap.smul_apply,LinearMap.comp_apply,lapply_apply,
        lsingle_apply,single_eq_same,map_smul,diag_apply,smul_smul,he]
      rw [mul_comm (u _ _)]
    simp only [A,B,move,LinearMap.smul_apply,LinearMap.comp_apply,lapply_apply,
      single_eq_of_ne (Ne.symm hk),smul_zero,map_zero]
  refine ⟨A,B,fun x ↦ LinearMap.congr_fun h x,?_,?_⟩ <;> simp [A,B,move]

theorem harmonics (hu : Solution d b t u) : Nonempty (Harmonics d b t u) := by
  classical
  let v := fun k l ↦ if h : allowed d k l then single (⟨(k,l),h⟩ : Degree d) (1:ℂ) else 0
  have e (k l) (h : allowed d k l) : v k l = single (⟨(k,l),h⟩ : Degree d) 1 :=
    dif_pos h
  have nz (k l) (h : allowed d k l) : v k l ≠ 0 := by rw [e k l h]; simp
  have hs (k l) (h : allowed d k l) : diag d u (v k l) = u k l • v k l := by
    rw [e k l h,diag_apply]
  refine ⟨⟨_,diag d u,v,?_,nz,hs,?_,?_⟩⟩
  · obtain ⟨k,l,h,hne⟩ := hu.nonzero
    exact ⟨k,l,h,by rw [hs k l h]; exact smul_ne_zero hne (nz _ _ h)⟩
  · intro k l h
    rw [e _ _ h,e k l (by unfold allowed at *; omega)]
    exact edge _ _ (hu.left k l)
  intro k l h
  rw [e _ _ h,e k l (by unfold allowed at *; omega)]
  exact edge _ _ (hu.right k l)

end Solution
end Upq.Angular
end
