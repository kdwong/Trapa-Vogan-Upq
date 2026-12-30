import Upq.Aq.Induction

/-! # Changing the determinant exponents of a block parabolic -/
noncomputable section
namespace Upq.Aq
variable {p q : ℕ} {I J : Columns} {G : UnitaryPair p q}

def Layout.relabel (d : Layout J p q) (e : Fin J.length ≃ Fin I.length)
    (hr : ∀ t, I[e t].r = J[t].r) (hs : ∀ t, I[e t].s = J[t].s) : Layout I p q where
  top i := e (d.top i)
  bot i := e (d.bot i)
  top_count t := by
    obtain ⟨j,rfl⟩ := e.surjective t
    simp only [Equiv.apply_eq_iff_eq,d.top_count,hr]
  bot_count t := by
    obtain ⟨j,rfl⟩ := e.surjective t
    simp only [Equiv.apply_eq_iff_eq,d.bot_count,hs]

theorem Layout.relabel_block (d : Layout J p q) (e : Fin J.length ≃ Fin I.length)
    (hr hs) (i) : (d.relabel e hr hs).block i = e (d.block i) := by
  unfold block
  cases finSumFinEquiv.symm i <;> rfl

/-- An unchanged ordered decomposition retains the Levi pair and all the
normalized induction data. -/
def Parabolic.relabel (P : Parabolic G J) (d : Layout I p q)
    (h : ∀ i, (d.block i).val = (P.layout.block i).val) : Parabolic G I where
  layout := d
  B := P.B
  levi := P.levi
  pair := P.pair
  N := P.N
  onto := P.onto
  ideal := P.ideal.trans (by simp only [Layout.compactIdeal,ne_eq,Fin.ext_iff,h])
  levi_entries x := (P.levi_entries x).trans (by simp only [ne_eq,Fin.ext_iff,h])
  parabolic_entries x := (P.parabolic_entries x).trans (by simp only [Fin.lt_def,h])
  projection_entries x i j := (P.projection_entries x i j).trans (by simp only [Fin.ext_iff,h])
  levi_inclusion := P.levi_inclusion
  levi_adjoint := P.levi_adjoint

end Upq.Aq
end
