import Upq.Aq.TranslateLines

/-! # Every real parameter is a translate of one in the open chamber -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

namespace InitialLines
variable {u v : Fin q → ℕ}

def Translates (G : UnitaryPair p q) (σ : Perm (Fin q)) (u : Fin q → ℕ) : Prop :=
  ∀ γ ν, Realizable G σ (angular γ u) (radial ν u) → Realizable G σ γ ν

theorem zero : Translates G σ (fun _ ↦ 0) := by
  intro γ ν
  rw [show angular γ (fun _ ↦ 0) = γ by ext; simp [angular],
    show radial ν (fun _ ↦ 0) = ν by ext; simp [radial]]
  exact id

theorem Translates.add (hu : Translates G σ u) (hv : Translates G σ v) :
    Translates G σ (u+v) := by
  intro γ ν h
  apply hu
  apply hv
  convert h using 1
  · funext i; simp [angular,add_assoc]
  funext i; simp [radial]; ring

theorem Translates.multiple (hu : Translates G σ u) (m : ℕ) :
    Translates G σ (fun i ↦ m * u i) := by
  induction m with
  | zero => simpa using (zero (G := G) (σ := σ))
  | succ m ih => simpa [Nat.succ_mul,Pi.add_def] using ih.add hu

theorem staircase {k : ℕ} (hk : k ≤ q) :
    Translates G σ (fun i ↦ k - (σ.symm i).val) := by
  induction k with
  | zero => simpa using (zero (G := G) (σ := σ))
  | succ k ih =>
    have hs : Translates G σ (step σ (k+1)) := fun _ _ ↦ descend hk
    convert (ih (by omega)).add hs using 1
    funext i
    rw [Pi.add_apply,step]
    split <;> omega

theorem lift (σ : Perm (Fin q)) (ν : Fin q → ℝ) :
    ∃ u, Translates G σ u ∧ (∀ i, 0 ≤ radial ν u i) ∧ StrictAnti (radial ν u ∘ σ) := by
  let r := ∑ i, |ν i|
  have h (i : Fin q) : |ν i| ≤ r :=
    single_le_sum (f := fun j ↦ |ν j|) (fun j _ ↦ abs_nonneg _) (mem_univ i)
  obtain ⟨m,hm⟩ := exists_nat_gt (4*r)
  refine ⟨_,(staircase (σ := σ) (G := G) (k := q) le_rfl).multiple m,?_,?_⟩
  · intro i
    have he : m ≤ m * (q - (σ.symm i).val) :=
      Nat.le_mul_of_pos_right m (by omega)
    unfold radial
    have hh := (abs_le.mp (h i)).1
    linarith [show (m:ℝ) ≤ ↑(m * (q - (σ.symm i).val)) by exact_mod_cast he]
  intro i j hij
  have he : m * (q - j.val) + m ≤ m * (q - i.val) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left m (by omega)
  simp only [Function.comp_apply,radial,symm_apply_apply]
  have hh : (↑(m * (q - j.val)) : ℝ) + m ≤ ↑(m * (q - i.val)) := by exact_mod_cast he
  linarith [(abs_le.mp (h (σ i))).1,(abs_le.mp (h (σ j))).2]

end InitialLines
end Upq.Aq.Pf.Isotropic
end
