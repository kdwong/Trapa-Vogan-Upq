import Upq.SignedHeight

/-! # Induction from radial order to arbitrary signed order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {u v : Weight n} {σ : Perm (Fin n)} {D : Rows}


def FinalLabel (σ : Perm (Fin n)) (i : Fin n) : Prop := ∀ j, σ.symm j ≤ σ.symm i

theorem Endpoints.update (h : A.Endpoints u v) (i : Fin n) :
    A.Endpoints (Function.update u i (v i)) (Function.update v i (u i)) := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
    rcases h i with h|h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rw [Function.update_of_ne hj,Function.update_of_ne hj]
    exact h j

theorem signed_induction (ha : A.Presents D)
    (P : Perm (Fin n) → Weight n → Weight n → Prop)
    (base : P A.σ A.upperEnd A.lowerEnd)
    (step : ∀ (τ : Perm (Fin n)) a c, A.Endpoints a c → ∀ i j : Fin n, i.val+1 = j.val →
      orientationRadius a c (τ j) ≤ orientationRadius a c (τ i) →
      P τ a c → P (τ * swap i j) a c)
    (last : ∀ τ a c, A.Endpoints a c → ∀ i, FinalLabel τ i →
      P τ (Function.update a i (c i)) (Function.update c i (a i)) → P τ a c)
    (h : A.Endpoints u v) (σ : Perm (Fin n)) : P σ u v := by
  classical
  by_contra hn
  let F (m : ℤ) := ∃ τ a c, A.Endpoints a c ∧ ¬ P τ a c ∧ A.height τ a c = m
  have hb : ∃ b, ∀ m, F m → m ≤ b := by
    refine ⟨A.heightBound,?_⟩
    rintro _ ⟨τ,a,c,hac,_,rfl⟩
    exact hac.bound τ
  obtain ⟨_,⟨τ,a,c,hac,hbad,rfl⟩,hmax⟩ :=
    Int.exists_greatest_of_bdd hb ⟨_,σ,u,v,h,hn,rfl⟩
  have hs : Antitone (A.priority a c ∘ τ) := by
    suffices e : ∀ i j : Fin n, i.val+1 = j.val →
        A.priority a c (τ j) ≤ A.priority a c (τ i) by
      cases n with
      | zero => exact fun i ↦ Fin.elim0 i
      | succ n => exact Fin.antitone_iff_succ_le.mpr fun i ↦ e _ _ rfl
    intro i j hij
    by_contra! hh
    have hh' := priority_diff hh.le
    apply (height_swap (by omega : i < j) hh).not_ge
    apply hmax
    refine ⟨τ * swap i j,a,c,hac,fun he ↦ hbad ?_,rfl⟩
    have he' := step _ _ _ hac i j hij (by
      rw [Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh') (by norm_num)) he
    rwa [mul_assoc,swap_mul_self,mul_one] at he'
  have hp (i) : c i ≤ a i := by
    by_contra! hi
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k ↦ τ.symm k) ⟨i,mem_univ _⟩
    have he := priority_diff (show A.priority a c j ≤ A.priority a c i by
      simpa using hs (hj i (mem_univ _)))
    have hu : a j < c j := by omega
    exact (height_change (σ := τ) (A := A) hu).not_ge (hmax _
      ⟨τ,_,_,hac.update j,fun hh ↦ hbad (last τ a c hac j (fun k ↦ hj k (mem_univ _)) hh),rfl⟩)
  have he (i) : a i = (A.row i).u ∧ c i = (A.row i).v := by
    rcases hac i with h₀|⟨h₁,h₂⟩
    · exact h₀
    have := hp i
    have := (A.row i).valid
    constructor <;> omega
  have he₁ : a = A.upperEnd := funext fun i ↦ (he i).1
  have he₂ : c = A.lowerEnd := funext fun i ↦ (he i).2
  subst a c
  rw [ordered_fixed ha hs] at hbad
  exact hbad base

end Upq.Angular.Order
