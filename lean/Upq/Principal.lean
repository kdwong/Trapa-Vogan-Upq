import Upq.MatrixSymbol

/-! # Principal symbols of the generators -/

noncomputable section
namespace Upq.Kernel.PBW
variable {p q n : ℕ}

theorem filtered_scalar {u : UEA p q} (hu : u ∈ PBW.level n) :
    PBW.Filtered n (Kernel.scalar u) := by
  intro i j l k
  simp only [Kernel.scalar]
  split_ifs <;> first | exact hu | exact (PBW.level n).zero_mem

theorem top_scalar (u : UEA p q) (X : Mat p q) :
    PBW.top n (Kernel.scalar u) X = Kernel.scalar (PBW.symbol n u X) := by
  funext i j l k
  simp [Kernel.scalar, top, apply_ite (PBW.symbol n), ite_apply]

theorem filtered_first {A : Index p q → Index p q → UEA p q}
    (h : ∀ i j, A i j ∈ PBW.level n) : PBW.Filtered n (first A) := by
  intro i j l k
  unfold first
  split
  · exact h _ _
  · exact (PBW.level n).zero_mem

theorem filtered_second {A : Index p q → Index p q → UEA p q}
    (h : ∀ i j, A i j ∈ PBW.level n) : PBW.Filtered n (second A) := by
  intro i j l k
  unfold second
  split
  · exact h _ _
  · exact (PBW.level n).zero_mem

theorem top_first (A : Index p q → Index p q → UEA p q) (X : Mat p q) :
    PBW.top n (first A) X = first (fun i j ↦ PBW.symbol n (A i j) X) := by
  funext i j l k
  simp [first, top, apply_ite (PBW.symbol n), ite_apply]

theorem top_second (A : Index p q → Index p q → UEA p q) (X : Mat p q) :
    PBW.top n (second A) X = second (fun i j ↦ PBW.symbol n (A i j) X) := by
  funext i j l k
  simp [second, top, apply_ite (PBW.symbol n), ite_apply]

theorem diagonal_mem (i j : Index p q) :
    (diagonal sign i j : UEA p q) ∈ PBW.level 0 := by
  unfold diagonal
  split
  · exact PBW.scalar _
  · exact (PBW.level 0).zero_mem

theorem diagonal_symbol (X : Mat p q) :
    (fun i j ↦ PBW.symbol 0 (diagonal sign i j) X) = fun i j ↦ J p q j i := by
  rw [← diag_J]
  funext i j
  unfold diagonal
  split <;> simp [PBW.scalar_symbol]

theorem one_mem : (1 : UEA p q) ∈ PBW.level 0 := by simpa using PBW.scalar 1

theorem one_symbol (X : Mat p q) : PBW.symbol 0 1 X = 1 := by simpa using PBW.scalar_symbol 1 X

theorem filtered_contract : PBW.Filtered 0 (contraction (Index p q) (UEA p q)) := by
  intro i j l k
  simp only [contraction]
  split_ifs <;> first | exact PBW.one_mem | exact (PBW.level 0).zero_mem

theorem top_contract (X : Mat p q) :
    PBW.top 0 (contraction (Index p q) (UEA p q)) X = contraction (Index p q) ℂ := by
  funext i j l k
  simp [contraction, top, apply_ite (PBW.symbol 0), ite_apply, PBW.one_symbol]

end Upq.Kernel.PBW
