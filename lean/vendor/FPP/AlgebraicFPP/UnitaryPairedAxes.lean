import SharedGK.Modules.Basic

/-! The definite matrix units associated with a pair of opposite split axes. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Two disjoint sets of coordinate axes indexed by the pairs of
split weights. -/
structure PairedAxes (I J : Type) where
  first : I ↪ J
  last : I ↪ J
  separate : ∀ i j, first i ≠ last j

namespace PairedAxes
variable (a : PairedAxes I J)

/-- The sum or difference of the two split basis vectors. -/
def vector (s : ℂ) (i : I) : J → ℂ :=
  Pi.single (a.first i) 1 + s • Pi.single (a.last i) 1

/-- A matrix unit between the two definite eigenspaces, in split
coordinates. The coefficient $1/2$ is the inverse squared norm. -/
def unit (s t : ℂ) (i j : I) : Matrix J J ℂ :=
  (2 : ℂ)⁻¹ • vecMulVec (a.vector s i) (a.vector t j)

theorem vector_dot (s t : ℂ) (i j : I) :
    a.vector s i ⬝ᵥ a.vector t j = if i = j then 1 + s*t else 0 := by
  rw [vector,vector,add_dotProduct,smul_dotProduct,single_dotProduct,single_dotProduct]
  have hn := a.separate i j
  have hm := (a.separate j i).symm
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply,a.separate,Ne.symm (a.separate i i)]
  simp [Pi.single_apply,h,Ne.symm h,hn,hn.symm,hm,hm.symm]

theorem unit_mul (s t u v : ℂ) (i j k l : I) :
    a.unit s t i j * a.unit u v k l =
      (if j = k then (1 + t*u) / 2 else 0) • a.unit s v i l := by
  rw [unit,unit,unit,smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec,
    a.vector_dot,vecMulVec_smul]
  by_cases h : j = k <;> simp only [h,↓reduceIte,smul_smul] <;>
    congr 1 <;> ring

theorem unit_trace (s t : ℂ) (i j : I) :
    (a.unit s t i j).trace = if i = j then (1 + s*t) / 2 else 0 := by
  rw [unit,trace_smul,trace_vecMulVec,a.vector_dot]
  by_cases h : i = j
  · subst j; simp <;> ring
  simp [h,Ne.symm h]

private theorem vector_matrix (i j : J) :
    vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) = Matrix.single i j 1 :=
  (Matrix.single_eq_single_vecMulVec_single i j).symm

theorem unit_expansion (s t : ℂ) (i j : I) :
    a.unit s t i j = (2 : ℂ)⁻¹ •
      (Matrix.single (a.first i) (a.first j) 1 + t • Matrix.single (a.first i) (a.last j) 1 +
       s • Matrix.single (a.last i) (a.first j) 1 + (s*t) • Matrix.single (a.last i) (a.last j) 1) := by
  simp only [unit,vector,add_vecMulVec,vecMulVec_add,smul_vecMulVec,vecMulVec_smul,
    vector_matrix,smul_add,smul_smul,add_assoc,mul_comm]
  ac_rfl

theorem triangular_unit (s : ℂ) (i j : I) :
    a.unit (-s) s i j + a.unit s s i j =
      Matrix.single (a.first i) (a.first j) 1 + s • Matrix.single (a.first i) (a.last j) 1 := by
  rw [a.unit_expansion,a.unit_expansion]
  module

end PairedAxes

end UnitaryDeterminant

end ClassicalFPP
