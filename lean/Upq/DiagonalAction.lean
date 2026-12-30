import Upq.CovariantColumn
import Upq.Contraction

/-! # Covariance under the diagonal compact group on the paired axes -/

noncomputable section
open LinearMap Finset
namespace Upq
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
namespace Axes
variable {p : ℕ} (a : Axes p n) {E : Compact.Action p n V}

def diagonal (E : Compact.Action p n V) (i j : Fin n) := a.H E i j + D E i j

theorem diagonal_eq (i j : Fin n) : a.diagonal E i j = a.X E i j + a.Y E i j := by
  rw [diagonal,a.split_D]
  abel

theorem covariant_Y (h : TensorPair.MatrixUnits E) :
    ClassicalFPP.SpectralPolynomial.MatrixUnit.Covariant (a.diagonal E) (a.Y E) := by
  intro i j k l
  change commutator (a.diagonal E i j) (a.Y E k l) = _
  simp only [diagonal,Y,H,B,C,D,upper,map_smul,map_add,map_sub,
    LinearMap.add_apply,unit_bracket h,Sum.inl.injEq,Sum.inr.injEq,
    Equiv.apply_eq_iff_eq,reduceCtorEq,if_false]
  split_ifs <;> module

variable {a} {L : Entry n W} {S : Column n W V}

theorem under_diagonal (hS : Column.Equivariant (D E) L S)
    (hf : ∀ i v, FixedUpper E (S i v)) :
    Column.Equivariant (a.diagonal E) L S := by
  intro i j k v
  rw [diagonal,LinearMap.add_apply,H,hf k v,zero_add,hS]

theorem transformed_Y (h : TensorPair.MatrixUnits E) (hS : Column.Equivariant (D E) L S)
    (hf : ∀ i v, FixedUpper E (S i v)) (s : ℂ) :
    Column.Equivariant (a.diagonal E) L (Column.act (a.Y E) s S) :=
  Column.transform (a.covariant_Y h) (under_diagonal hS hf) s

end Axes
end Upq
