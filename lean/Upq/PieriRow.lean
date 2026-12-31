import Upq.TauCetiPieri
import Upq.CompactTheory

/-! # Lifting a highest vector through a prescribed one-box change -/

noncomputable section
namespace Upq.PieriFormula
open TensorPair
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
variable {E : Operators (Fin n) M} {μ ν : Fin n → ℝ} {v : M} {t : Fin n}
  {S : Submodule ℂ M}

def dir (b : Bool) : ℤ := if b then -1 else 1

def tensor {ι : Type} [DecidableEq ι] (b : Bool) (E : Operators ι M) :=
  if b then dual E else defining E

theorem dualLift (br : Bracket E) (hv : Top E μ v) (hs : v ∈ S)
    (hst : ∀ i j, ∀ x ∈ S, E i j x ∈ S) (hn : Antitone ν)
    (he : ∀ i, ν i = μ i + if i = t then (-1 : ℝ) else 0) :
    ∃ x, Top (dual E) ν x ∧ (∀ i, x i ∈ S) ∧ x t = v := by
  have hlt (s : Fin n) (h : t < s) : μ s < μ t := by
    have hh := hn h.le
    rw [he,he,if_neg h.ne',if_pos rfl] at hh
    linarith
  refine ⟨pieriVec μ v t E,⟨?_,?_⟩,pieriVec_mem S hs hst,pieriVec_self⟩
  · intro i
    funext j
    rw [dual_apply,lie_single_self_pieriVec br hv,Pi.smul_apply,he]
    by_cases h : j = i
    · subst j
      by_cases a : i = t <;> simp [a,sub_eq_add_neg,add_smul]
    · simp only [Pi.add_apply,Pi.sub_apply,Pi.single_eq_of_ne (Ne.symm h),if_neg h,add_zero,sub_zero]
      by_cases a : i = t <;> simp [a,sub_eq_add_neg]
  · intro i j hij
    funext k
    rw [dual_apply,lie_single_pieriVec br hv hlt k hij]
    by_cases h : k = j
    · subst k; simp
    · simp [h,Ne.symm h]

theorem lift (b : Bool) (br : Bracket E) (hv : Top E μ v) (hs : v ∈ S)
    (hst : ∀ i j, ∀ x ∈ S, E i j x ∈ S) (hn : Antitone ν)
    (he : ∀ i, ν i = μ i + if i = t then (dir b : ℝ) else 0) :
    ∃ x, Top (tensor b E) ν x ∧ (∀ i, x i ∈ S) ∧ x t = v := by
  cases b
  case true => exact dualLift br hv hs hst hn (by simpa [dir] using he)
  let F := fun i j : Fin n ↦ -E j.rev i.rev
  have hb : Bracket F := by
    intro i j k l x
    simp only [F,LinearMap.neg_apply,map_neg,neg_neg]
    rw [br]
    simp only [Fin.rev_involutive.injective.eq_iff]
    split_ifs <;> simp
    abel
  have hF : Top F (fun i ↦ -μ i.rev) v := by
    refine ⟨fun i ↦ ?_,fun i j hij ↦ ?_⟩
    · simp [F,hv.diag]
    · simp [F,hv.kill _ _ (Fin.rev_lt_rev.mpr hij)]
  have hf (i j) : ∀ x ∈ S, F i j x ∈ S := fun x hx ↦ S.neg_mem (hst _ _ x hx)
  have hν : Antitone (fun i : Fin n ↦ -ν i.rev) := fun _ _ hij ↦
    neg_le_neg (hn (Fin.rev_le_rev.mpr hij))
  obtain ⟨x,hx,hxs,hxt⟩ := dualLift (t := t.rev) hb hF hs hf hν (by
    intro i
    simp only [he,show i.rev = t ↔ i = t.rev from Fin.rev_involutive.eq_iff]
    split_ifs <;> simp [dir]
    ring)
  refine ⟨fun i ↦ x i.rev,⟨?_,?_⟩,fun i ↦ hxs _,hxt⟩
  · intro i
    funext k
    have h := congrFun (hx.diag i.rev) k.rev
    simp only [dual_apply,F,LinearMap.neg_apply,Fin.rev_rev,Pi.smul_apply,Complex.ofReal_neg,
      neg_smul,Fin.rev_involutive.injective.eq_iff,← neg_add',neg_inj] at h
    exact h
  · intro i j hij
    funext k
    have h := congrFun (hx.kill _ _ (Fin.rev_lt_rev.mpr hij)) k.rev
    simp only [dual_apply,F,LinearMap.neg_apply,Fin.rev_rev,Pi.zero_apply,
      Fin.rev_involutive.injective.eq_iff,← neg_add',neg_eq_zero] at h
    exact h

end Upq.PieriFormula
