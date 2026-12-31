import Upq.Aq.CoordinatesMap

/-! # Extending a matrix by zero on the complementary coordinates -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Corner
variable {ι κ : Type} (u : ι ↪ κ)

def insert : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun x := Matrix.of fun i j ↦
    if hi : i ∈ Set.range u then
      if hj : j ∈ Set.range u then x hi.choose hj.choose else 0
    else 0
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    split_ifs <;> simp
  map_smul' a x := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split_ifs <;> simp

theorem entry (x : Matrix ι ι ℂ) (i j : ι) : insert u x (u i) (u j) = x i j := by
  have h (a : ι) : u a ∈ Set.range u := ⟨a,rfl⟩
  have he (a : ι) : (h a).choose = a := u.injective (h a).choose_spec
  simp only [insert,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,dif_pos (h _),he]

theorem absent (x : Matrix ι ι ℂ) (i j : κ) (h : i ∉ Set.range u ∨ j ∉ Set.range u) :
    insert u x i j = 0 := by
  simp only [insert,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  rcases h with hi|hj
  · rw [dif_neg hi]
  split <;> simp

theorem restrict (x : Matrix ι ι ℂ) :
    (insert u x).submatrix u u = x := Matrix.ext (entry u x)

theorem unique {x : Matrix κ κ ℂ}
    (h : ∀ i j, i ∉ Set.range u ∨ j ∉ Set.range u → x i j = 0) :
    insert u (x.submatrix u u) = x := by
  ext i j
  by_cases he : i ∉ Set.range u ∨ j ∉ Set.range u
  · rw [absent _ _ _ _ he,h _ _ he]
  push Not at he
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := he
  exact entry u _ _ _

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem commutator {x : Matrix κ κ ℂ} (y : Matrix ι ι ℂ)
    (h : ∀ i j, j ∉ Set.range u → x (u i) j = 0 ∧ x j (u i) = 0) :
    ⁅x, insert u y⁆ = insert u ⁅x.submatrix u u,y⁆ := by
  have hx : ∀ i j, i ∉ Set.range u ∨ j ∉ Set.range u → ⁅x, insert u y⁆ i j = 0 := by
    intro i j hij
    rw [LieRing.of_associative_ring_bracket,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ∈ Set.range u
    · obtain ⟨a,rfl⟩ := ht
      rcases hij with hi|hj
      · rw [(h a _ hi).2,absent _ _ _ _ (.inl hi), zero_mul,zero_mul,sub_zero]
      rw [(h a _ hj).1,absent _ _ _ _ (.inr hj), mul_zero,mul_zero,sub_zero]
    rw [absent _ _ _ _ (.inl ht),absent _ _ _ _ (.inr ht),mul_zero,zero_mul,sub_zero]
  refine (unique u hx).symm.trans ?_
  rw [LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket,
    Matrix.submatrix_sub,Pi.sub_apply,Pi.sub_apply,GroupMatrix.submatrix_mul u u.injective _ (fun i j hj ↦ (h i j hj).1),
    GroupMatrix.submatrix_mul u u.injective _ (fun _ _ hj ↦ absent u y _ _ (.inr hj)),restrict]

def lie : Matrix ι ι ℂ →ₗ⁅ℂ⁆ Matrix κ κ ℂ where
  toLinearMap := insert u
  map_lie' {x y} := by
    change insert u ⁅x,y⁆ = ⁅insert u x,insert u y⁆
    rw [commutator u y (fun i j hj ↦ ⟨absent u x _ _ (.inr hj),absent u x _ _ (.inl hj)⟩),restrict]

end Corner
end Upq.Aq.Nest
end
