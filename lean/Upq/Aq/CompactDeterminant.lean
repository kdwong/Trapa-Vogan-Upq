import Upq.Aq.Grades
import ClassicalFPP.ExteriorTangent
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # The compact tangent space for three upper blocks

Positive entries go from an earlier block to a later one. On the other
entries the action is the contragredient for the trace pairing. -/

noncomputable section
open ClassicalFPP ClassicalFPP.LieCochain Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Relative.Wedge
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m j : ℕ}

abbrev Node (p m : ℕ) := Fin m ⊕ Fin p ⊕ Fin m

abbrev Pos (p m : ℕ) := ((Fin m × Fin p) ⊕ (Fin p × Fin m)) ⊕ (Fin m × Fin m)

abbrev Root (p m : ℕ) := Pos p m ⊕ Pos p m

abbrev Plus (p m : ℕ) := Pos p m → ℂ
abbrev Tangent (p m : ℕ) := Root p m → ℂ
abbrev Mat (p m : ℕ) := Matrix (Node p m) (Node p m) ℂ

def ends : Pos p m → Node p m × Node p m
  | .inl (.inl (i,k)) => (.inl i,.inr (.inl k))
  | .inl (.inr (k,i)) => (.inr (.inl k),.inr (.inr i))
  | .inr (i,j) => (.inl i,.inr (.inr j))

theorem injective : Function.Injective (ends (p := p) (m := m)) := by
  rintro ((⟨i,k⟩|⟨k,i⟩)|⟨i,j⟩) ((⟨a,b⟩|⟨a,b⟩)|⟨a,b⟩) <;> simp [ends]

theorem count (p m : ℕ) : Fintype.card (Pos p m) = middle p m := by
  simp [Pos,middle,one,two]

def positive (A : Mat p m) : Matrix (Pos p m) (Pos p m) ℂ :=
  Matrix.of fun a b ↦
    (if (ends b).2 = (ends a).2 then A (ends a).1 (ends b).1 else 0) -
    (if (ends b).1 = (ends a).1 then A (ends b).2 (ends a).2 else 0)

def action (A : Mat p m) : Module.End ℂ (Tangent p m) :=
  (Matrix.fromBlocks (positive A) 0 0 (-(positive A).transpose)).toLin'

def plus (A : Mat p m) : Module.End ℂ (Plus p m) := (positive A).toLin'

def height : Node p m → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr _) => -1

def grade (a : Pos p m) := height (ends a).1 - height (ends a).2

theorem grade_pos (a : Pos p m) : 0 < grade a := by
  rcases a with ((⟨i,k⟩|⟨k,i⟩)|⟨i,j⟩) <;> simp [grade,ends,height]

def signed : Root p m → ℤ := Sum.elim grade (-grade)

def D (p m : ℕ) : Mat p m := Matrix.diagonal fun i ↦ (height i : ℂ)

theorem diagonal (p m : ℕ) :
    positive (D p m) = Matrix.diagonal (fun a ↦ (grade a : ℂ)) := by
  ext a b
  rw [positive,Matrix.of_apply,Matrix.diagonal_apply]
  by_cases h : a = b
  · subst b
    simp [D,grade]
  rw [if_neg h]
  have he : ¬ ((ends b).1 = (ends a).1 ∧ (ends b).2 = (ends a).2) :=
    fun h' ↦ h (injective (Prod.ext h'.1 h'.2)).symm
  simp only [D,Matrix.diagonal_apply]
  by_cases hx : (ends b).1 = (ends a).1
  · have hy : (ends b).2 ≠ (ends a).2 := fun hy ↦ he ⟨hx,hy⟩
    rw [if_neg hy,if_pos hx,if_neg hy,sub_zero]
  rw [if_neg hx,if_neg (Ne.symm hx)]
  simp

theorem action_diagonal (p m : ℕ) :
    action (D p m) = (Matrix.diagonal (fun a ↦ (signed a : ℂ))).toLin' := by
  rw [action,diagonal,Matrix.diagonal_transpose]
  congr 1
  ext a b
  cases a <;> cases b <;> simp [Matrix.diagonal_apply,signed]

/-! ## The determinant of the positive compact root space -/

def χ (A : Mat p m) : ℂ :=
  ((p:ℂ) + m) * ((∑ i : Fin m, A (.inl i) (.inl i)) -
    ∑ i : Fin m, A (.inr (.inr i)) (.inr (.inr i)))

theorem trace (A : Mat p m) :
    LinearMap.trace ℂ (Plus p m) (plus A) = χ A := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Pos p m)),
    LinearMap.toMatrix_eq_toMatrix',plus,LinearMap.toMatrix'_toLin']
  simp only [Matrix.trace,Matrix.diag_apply,positive,Matrix.of_apply,if_true,
    Fintype.sum_sum_type,Fintype.sum_prod_type,ends,sum_sub_distrib,χ,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring

theorem χ_D (p m : ℕ) : χ (D p m) = 2 * m * ((p:ℂ) + m) := by
  simp [χ,D,height]
  ring

theorem χ_left (i j : Fin m) :
    χ (Matrix.single (.inl i) (.inl j) 1 : Mat p m) =
      if i = j then (p:ℂ) + m else 0 := by
  simp [χ,Matrix.single_apply,ite_and,mul_ite,eq_comm]

theorem χ_middle (i j : Fin p) :
    χ (Matrix.single (.inr (.inl i)) (.inr (.inl j)) 1 : Mat p m) = 0 := by
  simp [χ]

theorem χ_right (i j : Fin m) :
    χ (Matrix.single (.inr (.inr i)) (.inr (.inr j)) 1 : Mat p m) =
      if i = j then -((p:ℂ) + m) else 0 := by
  simp [χ,Matrix.single_apply,ite_and,mul_ite,eq_comm]
  split <;> simp

def inc : Plus p m →ₗ[ℂ] Tangent p m where
  toFun x := Sum.elim x 0
  map_add' x y := by funext a; cases a <;> simp
  map_smul' t x := by funext a; cases a <;> simp

def pr : Tangent p m →ₗ[ℂ] Plus p m := LinearMap.pi fun i ↦ LinearMap.proj (.inl i)

theorem inc_action (A : Mat p m) (x : Plus p m) : inc (plus A x) = action A (inc x) := by
  rw [action,plus,Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.fromBlocks_mulVec]
  have e₁ : (inc x) ∘ Sum.inl = x := rfl
  have e₂ : (inc x) ∘ Sum.inr = (0 : Plus p m) := rfl
  rw [e₁,e₂,Matrix.mulVec_zero,Matrix.mulVec_zero,Matrix.zero_mulVec,add_zero,add_zero]
  rfl

theorem pr_action (A : Mat p m) (x : Tangent p m) : pr (action A x) = plus A (pr x) := by
  rw [action,plus,Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec,add_zero]
  rfl

/-! ## Inclusion and projection of the exterior determinant line -/

abbrev Line (p m : ℕ) := ↥(⋀[ℂ]^(middle p m) (Plus p m))
abbrev Exterior (p m j : ℕ) := ↥(⋀[ℂ]^j (Tangent p m))

theorem dimension (p m : ℕ) : Module.finrank ℂ (Plus p m) = middle p m :=
  (Module.finrank_pi ℂ).trans (count p m)

def coordinate (p m : ℕ) : Line p m ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofFinrankEq (Line p m) ℂ (by
    unfold Line
    rw [exteriorPower.finrank_eq,dimension,Nat.choose_self,Module.finrank_self])

theorem line_action (A : Mat p m) (v : Line p m) :
    exteriorAction (plus A) (middle p m) v = χ A • v := by
  have he (k : ℕ) (hk : k = Module.finrank ℂ (Plus p m)) (w : ⋀[ℂ]^k (Plus p m)) :
      exteriorAction (plus A) k w = χ A • w := by
    subst k
    rw [topExteriorAction_eq_trace,trace]
  exact he _ (dimension p m).symm v

def volume (p m : ℕ) : Exterior p m (middle p m) :=
  exteriorPower.map _ inc ((coordinate p m).symm 1)

def coefficient (p m : ℕ) : Exterior p m (middle p m) →ₗ[ℂ] ℂ :=
  (coordinate p m).toLinearMap.comp (exteriorPower.map _ pr)

theorem value (p m : ℕ) : coefficient p m (volume p m) = 1 := by
  have he : (pr (p := p) (m := m)).comp inc = LinearMap.id := rfl
  rw [coefficient,volume,LinearMap.comp_apply,← LinearMap.comp_apply (exteriorPower.map _ pr),
    ← exteriorPower.map_comp,he,exteriorPower.map_id,LinearMap.id_apply,
    LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

theorem volume_action (A : Mat p m) :
    exteriorAction (action A) (middle p m) (volume p m) = χ A • volume p m := by
  rw [volume,← exteriorAction_natural inc (plus A) (action A) (inc_action A),line_action,map_smul]

theorem coefficient_action (A : Mat p m) (v : Exterior p m (middle p m)) :
    coefficient p m (exteriorAction (action A) (middle p m) v) =
      χ A • coefficient p m v := by
  rw [coefficient,LinearMap.comp_apply,LinearMap.comp_apply,
    exteriorAction_natural pr _ _ (pr_action A),line_action,map_smul]

end Upq.Aq.Relative.Wedge

end
