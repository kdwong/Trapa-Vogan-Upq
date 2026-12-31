import Upq.BlockOperators

/-! # The trace theorem for the two diagonal general linear groups

Use the quiver with two vertices and one arrow for each of the four
blocks of each of X,Y,Z. A path is written by separating successive
occurrences of Y or Z by words in X and J. Both vertex projections are
linear combinations of I and J. The three degrees count X,Y,Z respectively. -/

noncomputable section
namespace Upq.Kernel

abbrev Triple (p q : ℕ) (V : Type) := Mat p q → Mat p q → Mat p q → V

inductive Path {p q : ℕ} : ℕ → ℕ → ℕ → Triple p q (Mat p q) → Prop
  | plain {n A} : Word n A → Path n 0 0 (fun X _ _ ↦ A X)
  | y {n m i j A F} : Word n A → Path m i j F →
      Path (n+m) (i+1) j (fun X Y Z ↦ A X * Y * F X Y Z)
  | z {n m i j A F} : Word n A → Path m i j F →
      Path (n+m) i (j+1) (fun X Y Z ↦ A X * Z * F X Y Z)

inductive Traces {p q : ℕ} : ℕ → ℕ → ℕ → Triple p q ℂ → Prop
  | constant (c : ℂ) : Traces 0 0 0 (fun _ _ _ ↦ c)
  | mul {n m i j k l A F} : Path n i j A → Traces m k l F →
      Traces (n+m) (i+k) (j+l) (fun X Y Z ↦ Matrix.trace (A X Y Z) * F X Y Z)

open Finset TensorPair Upq.Compact
variable {p q : ℕ}

/-- Infinitesimal invariance under simultaneous changes of basis. -/
def Simultaneous (F : Triple p q ℂ) : Prop :=
  ∀ a b : Index p q, sign a = sign b → ∀ X Y Z,
    HasDerivAt (fun t : ℂ ↦ F (X + t • direction a b X)
      (Y + t • direction a b Y) (Z + t • direction a b Z)) 0 0

private theorem word_path {n m i j : ℕ} {A : Mat p q → Mat p q}
    {F : Triple p q (Mat p q)} (ha : Word n A) (hf : Path m i j F) :
    ∃ r s u, Path r s u (fun X Y Z ↦ A X * F X Y Z) := by
  cases hf with
  | plain h => exact ⟨_,_,_,.plain (ha.mul h)⟩
  | y h h' =>
    have hh := Path.y (ha.mul h) h'
    simp only [Matrix.mul_assoc] at hh ⊢
    exact ⟨_,_,_,hh⟩
  | z h h' =>
    have hh := Path.z (ha.mul h) h'
    simp only [Matrix.mul_assoc] at hh ⊢
    exact ⟨_,_,_,hh⟩

private theorem append_path {n m i j k l : ℕ} {A B : Triple p q (Mat p q)}
    (ha : Path n i j A) (hb : Path m k l B) :
    ∃ r s u, Path r s u (fun X Y Z ↦ A X Y Z * B X Y Z) := by
  induction ha with
  | plain h => exact word_path h hb
  | y h _ ih =>
    obtain ⟨_,_,_,ht⟩ := ih
    have hh := Path.y h ht
    simp only [Matrix.mul_assoc] at hh ⊢
    exact ⟨_,_,_,hh⟩
  | z h _ ih =>
    obtain ⟨_,_,_,ht⟩ := ih
    have hh := Path.z h ht
    simp only [Matrix.mul_assoc] at hh ⊢
    exact ⟨_,_,_,hh⟩

namespace Triple
variable {n : ℕ}
abbrev Args (p q : ℕ) := Mat p q × Mat p q × Mat p q

def curry : (Args p q → ℂ) →ₗ[ℂ] Triple p q ℂ where
  toFun f X Y Z := f (X,Y,Z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def factors (n : ℕ) (z : Args p q) : Fin n ⊕ Bool → Mat p q
  | .inl _ => z.1
  | .inr true => z.2.1
  | .inr false => z.2.2

def markedArgs (L : Polynomial p q) (z : Args p q) := marked L z.1 z.2.1 z.2.2

theorem polynomial (L : Polynomial p q)
    (hh : ∀ i j l k, Homogeneous n (fun X ↦ L X i j l k)) :
    markedArgs L ∈ LinearMap.range (Invariant.coefficient (factors (p := p) (q := q) n)) := by
  let S := LinearMap.range (Invariant.coefficient (factors (p := p) (q := q) n))
  have h (i j k l : Index p q) :
      (fun z : Args p q ↦ z.2.1 i j * (L z.1 i j l k * z.2.2 l k)) ∈ S := by
    have hm := (hh i j l k).monomials (fun z : Args p q ↦ z.1) S
      (fun z ↦ z.2.1 i j * z.2.2 l k) (by
        intro u v
        have he := Invariant.entry_product (factors (p := p) (q := q) n)
          (Sum.elim u (fun b ↦ if b then i else l)) (Sum.elim v (fun b ↦ if b then j else k))
        simpa only [Fintype.prod_sum_type,Fintype.prod_bool,Sum.elim_inl,Sum.elim_inr,factors,
          if_true, Bool.false_eq_true, if_false,mul_comm (∏ a, _)] using he)
    simpa only [mul_assoc,mul_comm (L _ _ _ _ _)] using hm
  have he : markedArgs L =
      ∑ i, ∑ j, ∑ k, ∑ l, (fun z : Args p q ↦ z.2.1 i j * (L z.1 i j l k * z.2.2 l k)) := by
    funext z
    simp only [markedArgs,marked,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,act_apply,
      Finset.mul_sum,Finset.sum_apply]
  rw [he]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.sum_mem fun k _ ↦ S.sum_mem fun l _ ↦ h i j k l

def isPath (A : Args p q → Mat p q) : Prop :=
  ∃ r s u, Path r s u (fun X Y Z ↦ A (X,Y,Z))

theorem isPath_mul (A B : Args p q → Mat p q) (ha : isPath A) (hb : isPath B) :
    isPath (fun z ↦ A z * B z) := by
  obtain ⟨_,_,_,ha⟩ := ha
  obtain ⟨_,_,_,hb⟩ := hb
  exact append_path ha hb

theorem letter_path (i : Fin n ⊕ Bool) (B : Mat p q) (hb : B ∈ ({1,J p q} : Set (Mat p q))) :
    isPath (fun z ↦ factors n z i * B) := by
  have hw : Word 0 (fun _ ↦ B) := by
    rcases hb with rfl | h
    · exact .one
    rw [Set.mem_singleton_iff.mp h]
    exact .row
  rcases i with i | (_|_)
  · exact ⟨_,_,_,.plain (Word.letter.mul hw)⟩
  · simpa only [isPath,factors,one_mul] using
      (show isPath (fun z : Args p q ↦ 1 * z.2.2 * B) from ⟨_,_,_,.z .one (.plain hw)⟩)
  · simpa only [isPath,factors,one_mul] using
      (show isPath (fun z : Args p q ↦ 1 * z.2.1 * B) from ⟨_,_,_,.y .one (.plain hw)⟩)

end Triple
end Upq.Kernel
