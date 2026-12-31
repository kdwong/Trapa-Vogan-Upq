import Upq.Aq.Refinement
import Upq.Aq.BlockSection
import Upq.Aq.FactorInduction

/-! # The distinguished summand and the complementary compact rows -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing

def restrictImage {g h : Type} [LieRing g] [LieRing h] [LieAlgebra ℂ g] [LieAlgebra ℂ h]
    (f : g →ₗ⁅ℂ⁆ h) (s : LieSubalgebra ℂ h) (hf : ∀ x, f x ∈ s) : g →ₗ⁅ℂ⁆ s :=
  { f.toLinearMap.codRestrict s.toSubmodule hf with
    map_lie' {x y} := Subtype.ext (f.map_lie x y) }

namespace Within
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

variable (u) (G)
local notation "ι" => Fin (r+s)
set_option backward.isDefEq.respectTransparency false

def rowBlock {Q : Parabolic H B} {k : Fin B.length} (i : Fin (r+s)) : Fin B.length × Prop :=
  (Q.layout.block i, Q.layout.block i = k ∨ i.val < r)

/-- The distinguished full matrix block and the two compact parts
of every other Levi block. -/
abbrev subalgebra {k : Fin B.length} : LieSubalgebra ℂ Q.N.parabolic :=
  (matrixBlockLie (rowBlock (Q := Q) (k := k))).comap
    (H.coords.lie.toLieHom.comp Q.N.parabolic.incl)

theorem sub_mem (x : Q.N.parabolic) :
    x ∈ subalgebra (Q := Q) (k := k) ↔
      ∀ i j, rowBlock (Q := Q) (k := k) i ≠ rowBlock (Q := Q) (k := k) j →
        H.coords.lie x.val i j = 0 := Iff.rfl

theorem diagonal_mem (x : subalgebra (Q := Q) (k := k)) : x.val.val ∈ Q.levi :=
  (Q.levi_entries _).mpr fun i j hij ↦ x.property i j fun e ↦ hij (congrArg Prod.fst e)

theorem outer (i j : ι) (hi : Q.layout.block i ≠ k) (h : ¬ (i.val < r ↔ j.val < r)) :
    rowBlock (Q := Q) (k := k) i ≠ rowBlock (Q := Q) (k := k) j := by
  intro he
  have hb : Q.layout.block i = Q.layout.block j := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  simp only [rowBlock,← hb,hi,false_or] at hv
  exact h (iff_of_eq hv)

theorem ofRow {x : Q.N.parabolic} (hd : x.val ∈ Q.levi)
    (hc : Rows.splits (p := r) (q := s) (H.coords.lie x.val)) :
    x ∈ subalgebra (Q := Q) (k := k) := by
  intro i j h
  by_cases he : Q.layout.block i = Q.layout.block j
  · exact hc i j (fun hh ↦ h (Prod.ext he (propext (or_congr (by rw [he]) hh))))
  exact (Q.levi_entries _).mp hd i j he

def embed : G.g →ₗ⁅ℂ⁆ H.g :=
  H.coords.lie.symm.toLieHom.comp ((Corner.lie u.idx).comp G.coords.lie.toLieHom)

theorem embed_matrix (x : G.g) :
    H.coords.lie (u.embed G x) = Corner.insert u.idx (G.coords.lie x) :=
  H.coords.lie.apply_symm_apply _

theorem supported (x : G.g) (i j : ι)
    (h : Q.layout.block i ≠ k ∨ Q.layout.block j ≠ k) :
    H.coords.lie (u.embed G x) i j = 0 := by
  rw [embed_matrix]
  apply Corner.absent
  rwa [u.range,u.range]

def place : G.g →ₗ⁅ℂ⁆ Q.N.parabolic :=
  restrictImage (u.embed G) _ fun x ↦ (Q.parabolic_entries _).mpr fun i j hij ↦
    u.supported G x i j (by by_cases hi : Q.layout.block i = k
                            · exact .inr (fun hj ↦ hij.ne (hj.trans hi.symm))
                            exact .inl hi)

def includeBlock : G.g →ₗ⁅ℂ⁆ subalgebra (Q := Q) (k := k) :=
  restrictImage (u.place G) _ fun x i j hij ↦ u.supported G x i j (by
    by_contra! h
    apply hij
    simp [rowBlock,h.1,h.2])

def extract : Q.N.parabolic →ₗ⁅ℂ⁆ G.g :=
  (u.lieMap G (H := H)).comp (restrictImage (Q.levi.incl.comp Q.N.projection)
    (Q.layout.diag H) (fun x ↦ (Q.levi_entries _).mp (Q.N.projection x).property))

theorem extract_eq (x : Q.N.parabolic) : u.extract G x = u.corner G H x.val := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [corner_matrix]
  change G.coords.lie (u.lieMap G _) = _
  rw [matrix_lieMap]
  ext i j
  exact (Q.projection_entries x _ _).trans (if_pos ((u.member i).trans (u.member j).symm))

theorem section_eq (x : G.g) : u.extract G (u.place G x) = x := by
  rw [extract_eq]
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [corner_matrix]
  change (H.coords.lie (u.embed G x)).submatrix u.idx u.idx = _
  rw [embed_matrix,Corner.restrict]

theorem bracket (x : subalgebra (Q := Q) (k := k)) (y : G.g) :
    ⁅x, u.includeBlock G y⁆ = u.includeBlock G ⁅u.extract G x.val,y⁆ := by
  rw [extract_eq]
  apply Subtype.ext
  apply Subtype.ext
  apply H.coords.lie.injective
  change H.coords.lie ⁅x.val.val, u.embed G y⁆ = H.coords.lie (u.embed G _)
  rw [H.coords.lie.map_lie,embed_matrix,embed_matrix,G.coords.lie.map_lie,corner_matrix]
  apply Corner.commutator
  intro i j hj
  have he := (Q.levi_entries _).mp (diagonal_mem x)
  exact ⟨he _ _ (u.off i j hj),he _ _ (u.off i j hj).symm⟩

end Within
end Upq.Aq.Nest
end
