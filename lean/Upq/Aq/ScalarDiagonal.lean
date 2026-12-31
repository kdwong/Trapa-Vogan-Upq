import Upq.Aq.MatrixStage

/-! # Extension from a block subalgebra by a scalar diagonal -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
open UnitaryMatrixCoordinates ABPTV
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Within
open Matrix
variable (Q : Parabolic H B) (k : Fin B.length)
local notation "ι" => Fin (r+s)
local notation "M" => subalgebra (Q := Q) (k := k)

def weights (i : ι) : ℂ := if Q.layout.block i = k then 0 else ↑(i.val + 1 : ℕ)

theorem distinct (i j : ι) (hn : rowBlock (Q := Q) (k := k) i ≠ rowBlock (Q := Q) (k := k) j) :
    weights Q k i ≠ weights Q k j := by
  intro he
  apply hn
  unfold weights at he
  split_ifs at he with hi hj hj
  · simp [rowBlock,hi,hj]
  · exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.val) he.symm).elim
  · exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val) he).elim
  · have e : i = j := Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℂ) he))
    rw [e]

def diagonalElement : M :=
  ⟨⟨H.coords.lie.symm (Matrix.diagonal (weights Q k)),by
    apply (Q.parabolic_entries _).mpr
    rw [H.coords.lie.apply_symm_apply]
    intro i j hij
    exact diagonal_apply_ne _ (fun e ↦ (ne_of_lt hij) (congrArg _ e.symm))⟩,by
    apply (sub_mem _).mpr
    intro i j hij
    change H.coords.lie (H.coords.lie.symm _) i j = 0
    rw [H.coords.lie.apply_symm_apply]
    exact diagonal_apply_ne _ (fun e ↦ hij (congrArg _ e))⟩

theorem diagonal_matrix :
    H.coords.lie (diagonalElement Q k).val.val = Matrix.diagonal (weights Q k) :=
  H.coords.lie.apply_symm_apply _

variable {Q k}

theorem extract_diagonal (u : Within Q.layout k p q) (G : UnitaryPair p q) :
    u.extract G (diagonalElement Q k).val = 0 := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [extract_eq,corner_matrix,diagonal_matrix,map_zero]
  ext i j
  have hi : Q.layout.block (u.idx i) = k := (u.range _).mp ⟨i,rfl⟩
  simp [diagonal_apply,weights,hi]

variable (Q k)

/-- The commutator with this diagonal is invertible on the entries
between distinct blocks. -/
theorem difference (x : Q.N.parabolic) :
    ∃ y : Q.N.parabolic, x - ⁅(diagonalElement Q k).val,y⁆ ∈ M := by
  let a : Matrix ι ι ℂ := Matrix.of fun i j ↦ H.coords.lie x.val i j / (weights Q k i - weights Q k j)
  have ha : H.coords.lie.symm a ∈ Q.N.parabolic := by
    apply (Q.parabolic_entries _).mpr
    rw [H.coords.lie.apply_symm_apply]
    intro i j hij
    simp [a,(Q.parabolic_entries _).mp x.property i j hij]
  refine ⟨⟨_,ha⟩,(sub_mem _).mpr ?_⟩
  intro i j hij
  change H.coords.lie (x.val - ⁅(diagonalElement Q k).val.val,H.coords.lie.symm a⁆) i j = 0
  rw [map_sub,H.coords.lie.map_lie,diagonal_matrix,H.coords.lie.apply_symm_apply,
    Ring.lie_def,Matrix.sub_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm _ (weights Q k j),
    ← sub_mul]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ (sub_ne_zero.mpr (distinct Q k i j hij))).symm

variable {Q k} {Y Z : Representations.{0} Q.N.parabolicPair}

theorem commutator_zero {d : Q.N.parabolic} {c : ℂ} (hd : ∀ v, Y.action d v = c • v)
    (x : Q.N.parabolic) (v : Y.V) : Y.action ⁅d,x⁆ v = 0 := by
  rw [Y.action.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    hd,hd,map_smul,sub_self]

theorem extend_intertwiner (f : Y.V ≃ₗ[ℂ] Z.V)
    (hf : ∀ (x : M) v, f (Y.action x.val v) = Z.action x.val (f v))
    {c : ℂ} (hz : ∀ v, Z.action (diagonalElement Q k).val v = c • v) :
    Y.Intertwines Z f.toLinearMap := by
  have hy (v) : Y.action (diagonalElement Q k).val v = c • v :=
    f.injective (by rw [hf,hz,map_smul])
  apply (show ConnectedPair Q.N.parabolicPair from Q.realized.connected).intertwines
  intro x v
  obtain ⟨y,hxy⟩ := difference Q k x
  have he := hf ⟨_,hxy⟩ v
  dsimp only at he
  rw [map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,commutator_zero hz,
    commutator_zero hy,sub_zero,sub_zero] at he
  exact he

end Within
end Upq.Aq.Nest
end
