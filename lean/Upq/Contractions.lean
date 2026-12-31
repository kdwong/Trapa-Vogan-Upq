import Upq.ErasedSymbol
import Upq.LowerOperators

/-! # The first fundamental theorem for vectors and covectors

The moving vertex has dimension p. The stationary vertex of dimension n
has a loop, and the two remaining arrows join the vertices in opposite
directions. The upper block has been removed. -/

noncomputable section
namespace Upq
namespace Kernel
variable {p n : ℕ}

inductive Contracted : ℕ → (Mat p n → ℂ) → Prop
  | scalar (c : ℂ) : Contracted 0 (fun _ ↦ c)
  | zero (r : ℕ) : Contracted r (fun _ ↦ 0)
  | lower (i j : Fin n) : Contracted 1 (fun X ↦ X (.inr j) (.inr i))
  | pair (i j : Fin n) : Contracted 2 (fun X ↦
      ∑ a : Fin p, X (.inl a) (.inr i) * X (.inr j) (.inl a))
  | add {r f g} : Contracted r f → Contracted r g → Contracted r (fun X ↦ f X + g X)
  | mul {r m f g} : Contracted r f → Contracted m g → Contracted (r+m) (fun X ↦ f X * g X)

theorem Contracted.homogeneous {r : ℕ} {f : Mat p n → ℂ} (h : Contracted r f) :
    Homogeneous r f := by
  induction h with
  | scalar => exact .constant _
  | zero => exact .zero _
  | lower => exact .entry _ _
  | pair i j =>
    classical
    have aux (s : Finset (Fin p)) : Homogeneous 2 (fun X : Mat p n ↦
        ∑ a ∈ s, X (.inl a) (.inr i) * X (.inr j) (.inl a)) := by
      induction s using Finset.induction_on with
      | empty => simpa using Homogeneous.zero (p := p) (q := n) 2
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (Homogeneous.mul (n := 1) (m := 1) (.entry _ _) (.entry _ _)).add ih
    exact aux Finset.univ
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik


namespace Contractions
open Finset
def ring (p n : ℕ) : Submodule ℂ (Mat p n → ℂ) :=
  Submodule.span ℂ {f | ∃ d, Contracted d f}

theorem constant (c : ℂ) : (fun _ ↦ c) ∈ ring p n :=
  Submodule.subset_span ⟨0,.scalar _⟩

theorem product {f g : Mat p n → ℂ} (hf : f ∈ ring p n) (hg : g ∈ ring p n) :
    (fun X ↦ f X * g X) ∈ ring p n := by
  induction hf using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨_,hf⟩ := hf
    induction hg using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨_,hg⟩ := hg
      exact Submodule.subset_span ⟨_,hf.mul hg⟩
    | zero => simp only [Pi.zero_apply,mul_zero]; exact constant 0
    | add _ _ _ _ a b => simp only [Pi.add_apply,mul_add]; exact (ring p n).add_mem a b
    | smul c _ _ a =>
      simp only [Pi.smul_apply,mul_smul_comm]
      exact (ring p n).smul_mem c a
  | zero => simp only [Pi.zero_apply,zero_mul]; exact constant 0
  | add _ _ _ _ a b => simp only [Pi.add_apply,add_mul]; exact (ring p n).add_mem a b
  | smul c _ _ a =>
    simp only [Pi.smul_apply,smul_mul_assoc]
    exact (ring p n).smul_mem c a

theorem total {ι : Type} [Fintype ι] (f : ι → Mat p n → ℂ) (h : ∀ i, f i ∈ ring p n) :
    (fun X ↦ ∑ i, f i X) ∈ ring p n := by
  simp_rw [← Finset.sum_apply]
  exact Submodule.sum_mem _ (fun i _ ↦ h i)

theorem lower (i j : Fin n) : (fun X : Mat p n ↦ X (.inr i) (.inr j)) ∈ ring p n :=
  Submodule.subset_span ⟨1,.lower j i⟩

theorem pair (i j : Fin n) : (fun X : Mat p n ↦
    ∑ a : Fin p, X (.inr i) (.inl a) * X (.inl a) (.inr j)) ∈ ring p n := by
  have h : (fun X : Mat p n ↦ ∑ a : Fin p, X (.inl a) (.inr j) * X (.inr i) (.inl a))
      ∈ ring p n := Submodule.subset_span ⟨2,.pair j i⟩
  convert h using 1
  funext X
  exact sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Products of the erased variable and constant matrix units on the fixed summand. -/
inductive Chain : (Mat p n → Mat p n) → Prop
  | one : Chain (fun _ ↦ 1)
  | zero : Chain (fun _ ↦ 0)
  | step {A} : Chain A → Chain (fun X ↦ eraseUpper X * A X)
  | unit (i j : Fin n) {A} : Chain A →
      Chain (fun X ↦ Matrix.single (.inr i) (.inr j) 1 * A X)

variable {A B : Mat p n → Mat p n}

theorem Chain.mul (ha : Chain A) (hb : Chain B) : Chain (fun X ↦ A X * B X) := by
  induction ha with
  | one => simpa using hb
  | zero => simp only [zero_mul]; exact .zero
  | step _ ih => simp only [Matrix.mul_assoc]; exact .step ih
  | unit i j _ ih => simp only [Matrix.mul_assoc]; exact .unit i j ih

theorem Chain.letter {B : Mat p n} (h : B ∈ lowerUnits p n) :
    Chain (fun X ↦ eraseUpper X * B) := by
  apply Chain.step
  rcases h with rfl|rfl|⟨i,j,rfl⟩
  · exact .one
  · exact .zero
  simpa using Chain.unit (p := p) i j .one

/-- The lower entries of A and of the product of the lower-left block of X
with the upper-right block of A are polynomials in D and CB. -/
theorem Chain.entries (ha : Chain A) :
    (∀ i j : Fin n, (fun X ↦ A X (.inr i) (.inr j)) ∈ ring p n) ∧
    (∀ i j : Fin n, (fun X ↦ ∑ a : Fin p,
      X (.inr i) (.inl a) * A X (.inl a) (.inr j)) ∈ ring p n) := by
  induction ha with
  | one =>
    refine ⟨fun i j ↦ constant _,fun i j ↦ ?_⟩
    simp only [Matrix.one_apply, reduceCtorEq,if_false,mul_zero,sum_const_zero]
    exact constant _
  | zero =>
    refine ⟨fun i j ↦ constant _,fun i j ↦ ?_⟩
    simp only [Matrix.zero_apply,mul_zero,sum_const_zero]
    exact constant _
  | @unit i j A _ ih =>
    constructor
    · intro k l
      by_cases h : k = i
      · subst k
        simp only [Matrix.single_mul_apply_same,one_mul]
        exact ih.1 _ _
      simp only [Matrix.mul_apply,Matrix.single_apply,Sum.inr.injEq,Ne.symm h,
        false_and,if_false,zero_mul,sum_const_zero]
      exact constant _
    · intro k l
      simp only [Matrix.mul_apply,Matrix.single_apply,reduceCtorEq,false_and,if_false,
        zero_mul,mul_zero,sum_const_zero]
      exact constant _
  | @step A _ ih =>
    constructor
    · intro i j
      simp only [Matrix.mul_apply,Fintype.sum_sum_type,eraseUpper]
      exact (ring p n).add_mem (ih.2 i j)
        (total _ (fun k ↦ product (lower i k) (ih.1 k j)))
    · intro i j
      simp only [Matrix.mul_apply,Fintype.sum_sum_type,eraseUpper,zero_mul,
        sum_const_zero,zero_add,Finset.mul_sum,← mul_assoc]
      simp_rw [sum_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset (Fin n)))]
      simp_rw [← sum_mul]
      exact total _ (fun k ↦ product (pair i k) (ih.1 k j))

private theorem erased_trace (X M : Mat p n) :
    Matrix.trace (eraseUpper X * M) =
      (∑ i : Fin n, (eraseUpper X * M) (.inr i) (.inr i)) +
      (∑ i : Fin n, (M * eraseUpper X) (.inr i) (.inr i)) -
      ∑ i : Fin n, ∑ j : Fin n, M (.inr i) (.inr j) * X (.inr j) (.inr i) := by
  rw [Matrix.trace,Fintype.sum_sum_type]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_sum_type,eraseUpper,zero_mul,
    sum_const_zero,zero_add,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset (Fin n)))]
  simp only [mul_comm]
  abel

theorem Chain.trace (ha : Chain A) : (fun X ↦ Matrix.trace (A X)) ∈ ring p n := by
  induction ha with
  | one | zero => exact constant _
  | @unit i j A ha _ =>
    simp only [Matrix.trace_single_mul,one_smul]
    exact ha.entries.1 j i
  | @step A ha _ =>
    have hw : Chain (eraseUpper (p := p) (n := n)) := by
      simpa using Chain.step (p := p) (n := n) .one
    simp_rw [erased_trace]
    apply (ring p n).sub_mem
    · exact (ring p n).add_mem
        (total _ fun i ↦ (Chain.step ha).entries.1 i i)
        (total _ fun i ↦ (ha.mul hw).entries.1 i i)
    exact total _ fun i ↦ total _ fun j ↦ product (ha.entries.1 i j) (lower j i)

end Contractions
end Kernel
end Upq
