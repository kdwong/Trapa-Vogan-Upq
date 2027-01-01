import Upq.OscillatorGrid

/-! # Row and column weights of a monomial -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule

open MvPolynomial Finset
namespace Grid
variable {p q : ℕ}

abbrev Expo (p q r s : ℕ) := Slot p q r s →₀ ℕ

theorem coeff_move (f : Poly p q r s) (i : Slot p q r s) (m : Expo p q r s) :
    coeff m (move i i f) = (m i : ℂ) * coeff m f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [move,X_mul_pderiv_monomial,coeff_smul]
    by_cases h : n = m
    · subst n
      rw [nsmul_eq_mul]
    · simp [coeff_monomial,h]
  | add f g hf hg =>
    rw [move,map_add,mul_add,coeff_add,coeff_add,mul_add]
    exact congrArg₂ (· + ·) hf hg

def signedCount (i : Index p q) (j : Index r s) (n : ℕ) : ℝ :=
  if sign i = sign j then n else -(n : ℝ)

def rowWeight (m : Expo p q r s) (i : Index p q) :=
  ∑ j, signedCount i j (m (i,j))

def colWeight (m : Expo p q r s) (j : Index r s) :=
  ∑ i, signedCount i j (m (i,j))

theorem coeff_row (f : Poly p q r s) (i : Index p q) (m : Expo p q r s) :
    coeff m (row i i f) = (rowWeight m i : ℂ) * coeff m f := by
  simp only [row,rowWeight,coeff_sum,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  unfold signedCount
  split <;> simp [coeff_move]

theorem coeff_col (f : Poly p q r s) (j : Index r s) (m : Expo p q r s) :
    coeff m (col j j f) = (colWeight m j : ℂ) * coeff m f := by
  simp only [col,colWeight,coeff_sum,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  unfold signedCount
  split <;> simp [coeff_move]

theorem weight_degree (m : Expo p q r s) : (∑ i, |rowWeight m i|) ≤ (m.degree : ℝ) := by
  change _ ≤ ((m.sum (fun _ k ↦ k) : ℕ) : ℝ)
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
  simp only [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl ?_)
  intro j _
  unfold signedCount
  split <;> simp

theorem col_eigen {f : Poly p q r s} {i : Index r s} {c e : ℝ}
    (h : col i i f + (e : ℂ) • f = (c : ℂ) • f)
    {m} (hm : m ∈ f.support) : c - e = colWeight m i := by
  have he := congrArg (coeff m) h
  rw [coeff_add,coeff_col,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul,← add_mul] at he
  have he' := mul_right_cancel₀ (mem_support_iff.mp hm) he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← he',add_sub_cancel_right]

theorem col_degree (m : Expo p q r s) :
    ∑ j : Index r s, ∑ i : Index p q, (m (i,j) : ℝ) = (m.degree : ℝ) := by
  rw [sum_comm]
  change _ = ((m.sum (fun _ k ↦ k) : ℕ) : ℝ)
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
  simp only [Nat.cast_sum]

theorem col_counts (m : Expo p q r s) :
    ∃ u v : Index r s → ℕ, (∀ i, colWeight m i = (u i : ℝ) - v i) ∧
      (m.degree : ℝ) = ∑ i, ((u i : ℝ) + v i) := by
  refine ⟨fun i ↦ ∑ j, if sign j = sign i then m (j,i) else 0,
    fun i ↦ ∑ j, if sign j = sign i then 0 else m (j,i),?_,?_⟩
  · intro i
    simp only [colWeight,Nat.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold signedCount
    split <;> simp
  · rw [← col_degree m]
    simp only [Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split <;> simp

end Grid
open Grid
namespace Stage.Coordinates
variable {F : Stage S r s} {A : F.Actions} (C : Coordinates A a b)

theorem source_weight (hd : (r : ℤ)-s = a-b) {f} {μ : D.Weight}
    (hx : C.basis f ∈ highest A.U μ) {m} (hm : m ∈ f.support) (i : Index D.p D.q) :
    entry μ.val i - entry (vacuum D.p D.q a b) i = rowWeight m i := by
  have h := hx i i (by cases i <;> exact le_rfl)
  rw [C.source_action hd _ _ rfl,if_pos rfl,if_pos rfl,← map_smul] at h
  have he := congrArg (coeff m) (C.basis.injective h)
  rw [coeff_add,coeff_row,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul,← add_mul] at he
  have he' := mul_right_cancel₀ (mem_support_iff.mp hm) he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← he',add_sub_cancel_right]

theorem target_weight {f} {η : Dominant r s} (hx : C.basis f ∈ highest F.E.poly.E η)
    {m} (hm : m ∈ f.support) (i : Index r s) :
    entry η.val i - entry (vacuum r s 0 (D.q-D.p)) i = colWeight m i := by
  have h := hx i i (by cases i <;> exact le_rfl)
  rw [C.target_action _ _ rfl,if_pos rfl,if_pos rfl,← map_smul] at h
  exact col_eigen (C.basis.injective h) hm

include C in
theorem lower (hd : (r : ℤ)-s = a-b) : A.Lower a b := by
  intro μ d h
  obtain ⟨u,⟨hu,hx⟩,hn⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨f,rfl⟩ := C.basis.surjective u
  have hf : f ≠ 0 := fun h ↦ hn (h ▸ map_zero C.basis)
  obtain ⟨m,hm⟩ := support_nonempty.mpr hf
  rw [← (C.grade f d).mp hu m hm]
  simp only [degree,C.source_weight hd hx hm]
  exact weight_degree m

end Stage.Coordinates
end Upq.Oscillator
end
