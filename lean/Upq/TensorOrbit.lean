import Upq.TensorSlices

/-! # Symmetrized tensor products of commuting endomorphisms

The action of a sum of single-factor operators on a symmetrized
product has one summand for each factor. All identity factors yield
the same summand. Subtracting the other terms gives induction on the
number of prescribed factors. -/

noncomputable section
open Matrix Finset Function
namespace Upq.Invariant
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def orbit (A : ι → Mat α) : Mat (ι → α) :=
  ∑ σ : Equiv.Perm ι, box (A ∘ σ.symm)

omit [Fintype α] [DecidableEq α] in
private theorem orbit_swap (A : ι → Mat α) (B : Mat α) {i j : ι} (h : A i = A j) :
    orbit (update A i B) = orbit (update A j B) := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  intro σ
  congr 1
  funext k
  change update A i B (σ.symm k) = update A j B ((Equiv.swap i j) (σ.symm k))
  by_cases hi : σ.symm k = i
  · simp [hi]
  by_cases hj : σ.symm k = j
  · have hji : j ≠ i := fun e ↦ hi (hj.trans e)
    simp [hj,update_of_ne hji,update_of_ne hji.symm,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,update_of_ne hi,update_of_ne hj]

private theorem orbit_deriv (A : ι → Mat α) (B : Mat α) :
    derivation ι B * orbit A = ∑ i, orbit (update A i (B * A i)) := by
  simp only [orbit,Finset.mul_sum]
  rw [sum_comm (f := fun i (σ : Equiv.Perm ι) ↦ box (update A i (B * A i) ∘ σ.symm))]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [derivation,Finset.sum_mul]
  apply Fintype.sum_equiv σ.symm
  intro i
  rw [spot_mul,update_comp_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  rfl

theorem commute_nsmul {k : ℕ} (h : k ≠ 0) {X Y : Mat α} (hc : Commute X (k • Y)) :
    Commute X Y := by
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hc
  apply smul_right_injective (Mat α) (show (k : ℂ) ≠ 0 by exact_mod_cast h)
  simpa only [mul_smul_comm,smul_mul_assoc] using hc.eq

theorem commute_orbit (D : Set (Mat α)) (C : Mat (ι → α))
    (h : ∀ B ∈ central D, Commute C (derivation ι B))
    (A : ι → Mat α) (ha : ∀ i, A i ∈ central D) : Commute C (orbit A) := by
  have aux (s : Finset ι) (X : ι → Mat α) (hx : ∀ i, X i ∈ central D)
      (hs : ∀ i ∉ s, X i = 1) : Commute C (orbit X) := by
    induction s using Finset.induction_on generalizing X with
    | empty =>
      have he : X = fun _ ↦ 1 := funext fun i ↦ hs i (notMem_empty _)
      subst X
      exact Commute.sum_right _ _ _ fun _ _ ↦ by
        change Commute C (box (fun _ : ι ↦ (1 : Mat α)))
        rw [box_one]
        exact Commute.one_right _
    | @insert i s hi ih =>
      let Y := update X i 1
      have hy (j) : Y j ∈ central D := by
        by_cases he : j = i
        · subst j
          simp only [Y,update_self]
          intro B _
          rw [one_mul,mul_one]
        rw [show Y j = X j from update_of_ne he _ _]
        exact hx j
      have ht (j) (hj : j ∉ s) : Y j = 1 := by
        by_cases he : j = i
        · subst j; exact update_self _ _ _
        rw [show Y j = X j from update_of_ne he _ _]
        exact hs j (by simp [he,hj])
      let F (j : ι) := orbit (update Y j (X i * Y j))
      have all : Commute C (∑ j, F j) := by
        rw [show ∑ j, F j = derivation ι (X i) * orbit Y from (orbit_deriv Y (X i)).symm]
        exact (h _ (hx i)).mul_right (ih Y hy ht)
      have seen : Commute C (∑ j ∈ s, F j) := by
        apply Commute.sum_right
        intro j hj
        apply ih
        · intro k
          by_cases he : k = j
          · subst k; rw [update_self]
            intro B hb
            rw [← Matrix.mul_assoc,hx i B hb,Matrix.mul_assoc,hy j B hb,Matrix.mul_assoc]
          rw [update_of_ne he]; exact hy _
        · intro k hk
          rw [update_of_ne (show k ≠ j by rintro rfl; contradiction)]
          exact ht k hk
      have rest := all.sub_right seen
      rw [← sum_add_sum_compl s F,add_sub_cancel_left] at rest
      have hr (j) (hj : j ∈ sᶜ) : F j = orbit X := by
        have he := ht j (mem_compl.mp hj)
        unfold F
        rw [he,mul_one,orbit_swap Y _ (he.trans (ht i hi).symm)]
        simp [Y]
      rw [sum_congr rfl hr,sum_const] at rest
      have hn := (card_pos.mpr (show (sᶜ : Finset ι).Nonempty from ⟨i,mem_compl.mpr hi⟩)).ne'
      exact commute_nsmul hn rest
  exact aux univ A ha (by simp)

end Upq.Invariant
