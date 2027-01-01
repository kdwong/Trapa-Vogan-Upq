import Upq.OscillatorGrid

/-! # Inserting unused variables of opposite signatures -/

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

variable (c : Columns r s)
def insertVar (u : Slot p q r s) : Slot p q (r+1) (s+1) := (u.1,c.old u.2)

theorem insert_injective : Function.Injective (insertVar (p := p) (q := q) c) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (c.injective h₂)

def extend : Poly p q r s →ₐ[ℂ] Poly p q (r+1) (s+1) := rename (insertVar c)

theorem extension_injective : Function.Injective (extend (p := p) (q := q) c) :=
  rename_injective _ (insert_injective c)

theorem extend_degree {d : ℝ} {f : Poly p q r s} (hf : Homogeneous d f) :
    Homogeneous d (extend c f) := by
  intro m hm
  rw [extend,support_rename_of_injective (insert_injective c)] at hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  rw [Finsupp.degree_mapDomain]
  exact hf n hn

theorem move_extend (f : Poly p q r s) (i j : Index p q) (k l : Index r s) :
    move (i,c.old k) (j,c.old l) (extend c f) = extend c (move (i,k) (j,l) f) := by
  change X (insertVar c (i,k)) * pderiv (insertVar c (j,l)) (rename (insertVar c) f) =
    rename _ (X _ * pderiv _ f)
  rw [pderiv_rename (insert_injective c),map_mul,rename_X]

theorem vacant (f : Poly p q r s) (i : Index p q) {l : Index (r+1) (s+1)}
    (hl : l ∉ Set.range c.old) :
    pderiv (i,l) (extend c f) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨⟨j,k⟩,_,he⟩ := mem_image.mp (vars_rename (insertVar c) f h)
  exact hl ⟨k,congrArg Prod.snd he⟩

theorem sign_old (k : Index r s) : sign (c.old k) = sign k := by cases k <;> rfl

theorem row_extend (f : Poly p q r s) (i j : Index p q) :
    row i j (extend c f) = extend c (row i j f) := by
  rw [row,row,map_sum]
  symm
  apply Fintype.sum_of_injective c.old c.injective
  · intro l hl
    simp [move,vacant c f _ hl]
  · intro k
    simp only [sign_old,move_extend,apply_ite (extend c),map_neg]

theorem col_extend (f : Poly p q r s) (i j : Index r s) :
    col (c.old i) (c.old j) (extend c f) = extend c (col i j f) := by
  rw [col,col,map_sum]
  apply sum_congr rfl
  intro k _
  simp only [sign_old,move_extend,apply_ite (extend c),map_neg]

theorem col_vacant (f : Poly p q r s) {i : Index (r+1) (s+1)}
    (hi : i ∉ Set.range c.old) : col i i (extend c f) = 0 := by
  simp [col,move,vacant c f _ hi]

theorem top_vacant : Sum.inl c.top ∉ Set.range c.old := by
  rintro (⟨k | k,hk⟩) <;> simp [Columns.old] at hk

theorem bottom_vacant : Sum.inr c.bottom ∉ Set.range c.old := by
  rintro (⟨k | k,hk⟩) <;> simp [Columns.old] at hk

end Grid
end Upq.Oscillator
end
