import Upq.Aq.Column
import Upq.Aq.ReversePair
import Upq.Aq.BlockRepresentation

/-! # Interchanging the signature of every column -/
namespace Upq.Aq

namespace Column
def turn (c : Column) : Column := ⟨c.s,c.r,c.low,by have := c.pos; omega⟩

@[simp] theorem turn_turn (c : Column) : c.turn.turn = c := rfl
@[simp] theorem turn_r (c : Column) : c.turn.r = c.s := rfl
@[simp] theorem turn_s (c : Column) : c.turn.s = c.r := rfl
@[simp] theorem turn_low (c : Column) : c.turn.low = c.low := rfl
@[simp] theorem turn_size (c : Column) : c.turn.size = c.size := Nat.add_comm _ _
@[simp] theorem turn_high (c : Column) : c.turn.high = c.high := by simp [high]

end Column

def turn (J : Columns) : Columns := J.map Column.turn

@[simp] theorem turn_nil : turn [] = [] := rfl
@[simp] theorem turn_cons (c : Column) (J : Columns) : turn (c :: J) = c.turn :: turn J := rfl
@[simp] theorem turn_append (I J : Columns) : turn (I ++ J) = turn I ++ turn J := List.map_append
@[simp] theorem upper_turn (J : Columns) : upper (turn J) = lower J := by
  simp [upper,lower,turn,Function.comp_def]
@[simp] theorem lower_turn (J : Columns) : lower (turn J) = upper J := by
  simp [upper,lower,turn,Function.comp_def]
@[simp] theorem turn_turn (J : Columns) : turn (turn J) = J := by
  induction J <;> simp_all

end Upq.Aq

/-! # Reindexing the two rows of an ordered signature -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q} {H : UnitaryPair m n}
namespace ChangeSign
variable (G)

section
variable (d : Layout J p q)
local notation "ι" => Fin (p + q)
local notation "κ" => Fin (q + p)


def col (J : Columns) : Fin J.length ≃ Fin (turn J).length := finCongr (by simp [turn])

theorem turn_get (i : Fin J.length) : (turn J)[col J i] = J[i].turn := by
  simp [turn,col]
  rfl

theorem turn_exp (i : Fin J.length) : exponent (turn J) (col J i) = exponent J i := by
  have hr : (turn J).drop ((col J i).val+1) = turn (J.drop (i.val+1)) := List.map_drop.symm
  rw [exponent,turn_get,hr,exponent]
  simp only [rank_eq,upper_turn,lower_turn,Column.turn_low,Nat.add_comm (lower _)]

def layout : Layout (turn J) q p where
  top i := col J (d.bot i)
  bot i := col J (d.top i)
  top_count := by
    intro i
    obtain ⟨j,rfl⟩ := (col J).surjective i
    simp only [Equiv.apply_eq_iff_eq,d.bot_count,turn_get,Column.turn_r]
  bot_count := by
    intro i
    obtain ⟨j,rfl⟩ := (col J).surjective i
    simp only [Equiv.apply_eq_iff_eq,d.top_count,turn_get,Column.turn_s]

theorem block (i : κ) : (layout d).block i = col J (d.block (index q p i)) := by
  simp only [Layout.block,index,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem trace {x : UnitaryMatrixLie p q} {y : UnitaryMatrixLie q p}
    (he : ∀ i j, y i j = x (index q p i) (index q p j)) :
    (layout d).traces y = d.traces x := by
  unfold Layout.traces
  rw [← (index q p).sum_comp (fun i ↦ (exponent J (d.block i) : ℂ) * x i i)]
  simp only [block,turn_exp,he]

theorem determinants {x : UnitaryMatrixLie p q} {y : UnitaryMatrixLie q p}
    (he : ∀ i j, y i j = x (index q p i) (index q p j)) :
    (layout d).determinants y = d.determinants x := by
  change (∏ i, ((layout d).cut i y).det ^ exponent (turn J) i) =
    (∏ i, (d.cut i x).det ^ exponent J i)
  rw [← (col J).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : (layout d).fiber (col J i) ≃ d.fiber i :=
    Equiv.subtypeEquiv (index q p) (fun j ↦ by rw [block,Equiv.apply_eq_iff_eq])
  have h : (layout d).cut (col J i) y = (d.cut i x).submatrix e e := by
    ext u v
    exact he u.val v.val
  rw [h,Matrix.det_submatrix_equiv_self,turn_exp]

theorem ideal {R : Type} [CommRing R] {x : Matrix ι ι R} {y : Matrix κ κ R}
    (he : ∀ i j, y i j = x (index q p i) (index q p j)) :
    Ideal.span {z | ∃ i j, (layout d).block i ≠ (layout d).block j ∧ z = y i j} =
    Ideal.span {z | ∃ i j, d.block i ≠ d.block j ∧ z = x i j} := by
  apply congrArg (Ideal.span (α := R))
  ext z
  simp only [Set.mem_ofPred_eq,block,ne_eq,Equiv.apply_eq_iff_eq,he]
  exact (index q p).exists_congr fun i ↦ (index q p).exists_congr fun _ ↦ Iff.rfl

theorem off {x : UnitaryMatrixLie p q} {y : UnitaryMatrixLie q p}
    (he : ∀ i j, y i j = x (index q p i) (index q p j)) :
    (∀ i j, (layout d).block i ≠ (layout d).block j → y i j = 0) ↔
    (∀ i j, d.block i ≠ d.block j → x i j = 0) := by
  refine (index q p).forall_congr fun i ↦ (index q p).forall_congr fun j ↦ ?_
  simp only [block,ne_eq,Equiv.apply_eq_iff_eq,he]

theorem upper {x : UnitaryMatrixLie p q} {y : UnitaryMatrixLie q p}
    (he : ∀ i j, y i j = x (index q p i) (index q p j)) :
    (∀ i j, (layout d).block j < (layout d).block i → y i j = 0) ↔
    (∀ i j, d.block j < d.block i → x i j = 0) := by
  refine (index q p).forall_congr fun i ↦ (index q p).forall_congr fun j ↦ ?_
  simp only [block,he]
  exact Iff.rfl

theorem projection {u x : UnitaryMatrixLie p q} {v y : UnitaryMatrixLie q p}
    (hu : ∀ i j, v i j = u (index q p i) (index q p j))
    (he : ∀ i j, y i j = x (index q p i) (index q p j))
    (hp : ∀ i j, u i j = if d.block i = d.block j then x i j else 0) :
    ∀ i j, v i j = if (layout d).block i = (layout d).block j then y i j else 0 := by
  intro i j
  simp only [block,Equiv.apply_eq_iff_eq,hu,he,hp]
end

/-! ## Interchanging the compact factors of a parabolic

The pair, its Levi subgroup, the projection, and the normalized
induction functor remain unchanged. The reindexed entries give the same
Lie action and the same product of integral determinant powers. -/

private theorem exchange_induces (c : UnitarySignatureContext G.pair q p)
    (u : UnitaryMatrixCoordinates c) (hs : u.HasStandardCompactTypes)
    (hr : ∀ k, c.conjugation.coordinate.point (G.points k) = G.points k)
    (hk : ∀ i j, u.compactCoordinateMatrix i j =
      G.coords.compactCoordinateMatrix (index q p i) (index q p j))
    (hl : ∀ x i j, u.lie x i j = G.coords.lie x (index q p i) (index q p j))
    (X : Representations.{0} G.pair) (hx : Induces G J X) :
    Induces (exchange G c u hs hr) (turn J) X := by
  obtain ⟨P,Z,hz,e⟩ := hx
  let Q : Parabolic (exchange G c u hs hr) (turn J) :=
    { layout := layout P.layout
      B := P.B
      levi := P.levi
      pair := P.pair
      leviPresentation := P.leviPresentation
      N := P.N
      onto := P.onto
      ideal := P.ideal.trans (ideal P.layout hk).symm
      levi_entries := fun x ↦ (P.levi_entries x).trans (off P.layout (hl x)).symm
      parabolic_entries := fun x ↦ (P.parabolic_entries x).trans (upper P.layout (hl x)).symm
      projection_entries := fun x ↦ projection P.layout (hl (P.N.projection x).val)
        (hl x.val) (P.projection_entries x)
      levi_inclusion := P.levi_inclusion
      levi_adjoint := P.levi_adjoint }
  refine ⟨Q,Z,⟨hz.1,?_,?_⟩,e⟩
  · intro (x : P.levi) (v : Z.V)
    exact (hz.2.1 x v).trans (congrArg (· • v) (trace P.layout (hl x.val)).symm)
  intro (k : P.B →ₐ[ℂ] ℂ) (v : Z.V)
  let f := fun z ↦ k (P.N.compact.coordinate z)
  have he := determinants P.layout (x := G.coords.compactCoordinateMatrix.map f)
    (y := u.compactCoordinateMatrix.map f) (fun i j ↦ congrArg f (hk i j))
  exact (hz.2.2 k v).trans (congrArg (· • v) he.symm)

theorem forward (X : Representations.{0} G.pair) (hx : Induces G J X) :
    Induces (reverse G) (turn J) X :=
  exchange_induces G (context G) (coordinates G) (standard G) G.real
    (compact_entry G) (lie_entry G) X hx

theorem backward (X : Representations.{0} G.pair) (hx : Induces (reverse G) J X) :
    Induces G (turn J) X :=
  exchange_induces (reverse G) G.context G.coords G.highest G.real
    (compact_back G) (lie_back G) X hx

theorem interchange (X : Representations.{0} G.pair) :
    Induces G J X ↔ Induces (reverse G) (turn J) X := by
  refine ⟨forward G X,fun hx ↦ ?_⟩
  simpa only [turn_turn] using backward G X hx

end ChangeSign
end Upq.Aq

end
