import Upq.Aq.RealFibre

/-! # Matrix units in an isotropic basis -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
abbrev Axial (p q h : ℕ) := (Fin q ⊕ Fin h) ≃ Fin p

namespace Axial
variable (a : Axial p q h)

def std (i : Index p q) : Fin (p+q) → ℂ := Pi.single (finSumFinEquiv i) 1

/-- The first and second sets of lines are spanned by the sum and
difference of the two paired unit vectors. -/
def vector : AllSlots q h → (Fin (p+q) → ℂ)
  | .inl (.inl i) => std (.inl (a (.inl i))) + std (.inr i)
  | .inl (.inr i) => std (.inl (a (.inl i))) - std (.inr i)
  | .inr k => std (.inl (a (.inr k)))

def dual : AllSlots q h → (Fin (p+q) → ℂ)
  | .inl i => (2:ℂ)⁻¹ • vector a (.inl i)
  | .inr k => vector a (.inr k)

theorem dual_vector (i j : AllSlots q h) :
    dual a i ⬝ᵥ vector a j = if i = j then 1 else 0 := by
  have e (i j : Index p q) : std i ⬝ᵥ std j = (if i = j then (1:ℂ) else 0) := by
    simp only [std,single_dotProduct,one_mul,Pi.single_apply,Equiv.apply_eq_iff_eq]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp only [dual,vector,smul_dotProduct,add_dotProduct,sub_dotProduct,dotProduct_add,
      dotProduct_sub,e,smul_eq_mul,Sum.inl.injEq,Sum.inr.injEq,Equiv.apply_eq_iff_eq] <;>
      split_ifs <;> first | contradiction | norm_num1

theorem independent : LinearIndependent ℂ (vector a) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun v ↦ dual a i ⬝ᵥ v) hc
  simp only [dotProduct_sum,dotProduct_smul,dual_vector,smul_eq_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,if_true,dotProduct_zero] at he
  exact he

include a in
theorem card : Fintype.card (AllSlots q h) = p+q := by
  have he := Fintype.card_congr a
  simp only [Fintype.card_sum,Fintype.card_fin] at he ⊢
  omega

def basis : Module.Basis (AllSlots q h) ℂ (Fin (p+q) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (vector a) (independent a) (by rw [card a]; simp)

theorem basis_apply (i : AllSlots q h) : basis a i = vector a i := by simp [basis]

def matrix (i j : AllSlots q h) : UnitaryMatrixLie p q :=
  vecMulVec (vector a i) (dual a j)

theorem matrix_mul (i j k l : AllSlots q h) :
    matrix a i j * matrix a k l = if j = k then matrix a i l else 0 := by
  rw [matrix,matrix,vecMulVec_mul_vecMulVec,dual_vector]
  split <;> simp [matrix]

def root (G : UnitaryPair p q) (i j : AllSlots q h) := G.coords.lie.symm (matrix a i j)

def units (G : UnitaryPair p q) (T : Representations.{0} G.pair) : Units q h T.V :=
  fun i j ↦ T.action (root a G i j)

theorem bracket (G : UnitaryPair p q) (T : Representations.{0} G.pair) :
    TensorPair.MatrixUnits (units a G T) := by
  intro i j k l v
  have e := congrArg (fun F : Module.End ℂ T.V ↦ F v)
    ((G.coords.matrixAction T).map_lie (matrix a i j) (matrix a k l))
  rw [LieRing.of_associative_ring_bracket,matrix_mul,matrix_mul,map_sub,
    LieRing.of_associative_ring_bracket] at e
  simp only [eq_comm (a := l) (b := i)] at e
  split_ifs at * <;> simp only [map_zero,LinearMap.sub_apply,Module.End.mul_apply,
    LinearMap.zero_apply] at e <;> exact e.symm

end Axial

end Upq.Aq.Pf.Isotropic
end
