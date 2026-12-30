import Upq.CompactRoots

/-! # The finite string of a compact root -/

noncomputable section
namespace Upq.Angular.Space
open Module
variable {n : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V}

theorem Rational.root_power (h : L.Rational) (hij : i ≠ j) (hx : x ∈ L.weight γ)
    (k : ℕ) :
    L.E i i ((L.E i j ^ k) x) = ((γ i : ℂ) + k) • ((L.E i j ^ k) x) ∧
    L.E j j ((L.E i j ^ k) x) = ((γ j : ℂ) - k) • ((L.E i j ^ k) x) := by
  induction k with
  | zero => simpa using And.intro (hx i) (hx j)
  | succ k ih =>
    let v := (L.E i j ^ k) x
    have hi := h.bracket i i i j v
    have hj := h.bracket j j i j v
    rw [ih.1,map_smul,if_pos rfl,if_neg hij,sub_zero] at hi
    rw [ih.2,map_smul,if_neg hij.symm,if_pos rfl,zero_sub] at hj
    rw [pow_succ',End.mul_apply,Nat.cast_succ,← add_assoc,sub_add_eq_sub_sub,add_smul,sub_smul,
      one_smul]
    exact ⟨(sub_eq_iff_eq_add.mp hi).trans (add_comm _ _),
      (sub_eq_iff_eq_add.mp hj).trans (by rw [add_comm]; exact (sub_eq_add_neg _ _).symm)⟩

theorem Rational.string_end (h : L.Rational) (hij : i ≠ j) (hx : x ∈ L.weight γ)
    (hx0 : x ≠ 0) :
    ∃ k : ℕ, (L.E i j ^ k) x ≠ 0 ∧ L.E i j ((L.E i j ^ k) x) = 0 := by
  by_contra hn
  have hv (k : ℕ) : (L.E i j ^ k) x ≠ 0 := by
    induction k with
    | zero => simpa using hx0
    | succ k ih =>
      rw [pow_succ',End.mul_apply]
      exact fun he ↦ hn ⟨k,ih,he⟩
  let f : ℕ → ℂ := fun k ↦ (γ i : ℂ) + k
  have hi : Function.Injective f := by
    intro a b he
    exact_mod_cast (add_left_cancel he : (a : ℂ) = b)
  apply Set.infinite_range_of_injective hi
  apply (L.E i i).finite_hasEigenvalue.subset
  rintro _ ⟨k,rfl⟩
  exact End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.mpr
    ⟨End.mem_eigenspace_iff.mpr (h.root_power hij hx k).1,hv k⟩)

end Upq.Angular.Space
