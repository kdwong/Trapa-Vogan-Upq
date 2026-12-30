import Upq.Aq.LargeFlag
import Upq.Aq.Changes
import Upq.Aq.InvariantComplex
import Upq.Central

/-! # Passage to a simple quotient

When all infinitesimal coordinates belong to the unpaired staircase,
every simple quotient has upper invariants. It therefore suffices to
choose any simple quotient of the enlarged module. -/

noncomputable section
open ClassicalFPP UniversalEnvelopingAlgebra
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q h : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {L : Multiset ℤ} {d r : ℤ}

open CategoryTheory Representations

namespace Invariant
variable {Y : Representations.{0} G.pair}

theorem push_D (f : X ⟶ Y) (i j : Fin q) (v : (W G X).V) :
    (W G Y).D i j (push f v) = push f ((W G X).D i j v) := by
  have h := map_rho f (entryD p i j) v.val
  rw [map_entryD,map_entryD,units_eq,units_eq] at h
  exact Subtype.ext h.symm

theorem push_P (f : X ⟶ Y) (z : ℝ) (i j : Fin q) (v : (W G X).V) :
    (W G Y).P z i j (push f v) = push f ((W G X).P z i j v) := by
  have h := map_rho f (entryP p z i j) v.val
  rw [map_entryP,map_entryP,units_eq,units_eq] at h
  exact Subtype.ext h.symm

def change (f : X ⟶ Y) (hb : Function.Bijective (push f)) : (W G X).Change (W G Y) 0 where
  e := LinearEquiv.ofBijective _ hb
  lower := by intro i j x; simpa using! push_D f i j x
  poly := by intro z i j x; simpa using! push_P f z i j x

end Invariant

namespace Factor
variable (Q : G.SimpleQuotient X)

theorem spectrum (hs : Spectrum G X L) : Spectrum G Q.Y L := by
  obtain ⟨f,hf,h⟩ := hs
  exact ⟨f,hf,Central.row_iff.mpr
    ((Central.row_iff.mp h).of_surjective Q.map Q.onto (Invariant.map_rho Q.projection))⟩

def change (hs : (W G X).Simple)
    (hn : Nontrivial (W G Q.Y).V) : (W G X).Change (W G Q.Y) 0 := by
  letI := epi_of_surjective Q.projection Q.onto
  let F : (W G X).V →ₗ[ℂ] (W G Q.Y).V := Invariant.push Q.projection
  have ho : Function.Surjective F := Invariant.onto Q.projection
  have hst : (W G X).Stable F.ker := by
    constructor
    · intro i j x hx
      exact (Invariant.push_D Q.projection i j x).symm.trans
        ((congrArg ((W G Q.Y).D i j) (show F x = 0 from hx)).trans (map_zero _))
    · intro z i j x hx
      exact (Invariant.push_P Q.projection z i j x).symm.trans
        ((congrArg ((W G Q.Y).P z i j) (show F x = 0 from hx)).trans (map_zero _))
  refine Invariant.change Q.projection ⟨LinearMap.ker_eq_bot.mp ?_,ho⟩
  by_contra he
  exact (LinearMap.ne_zero_of_surjective ho) (LinearMap.ker_eq_top.mp (hs.2 _ hst he))

end Factor

theorem HC_nonzero (hn : Nontrivial (W G X).V) : Nontrivial X.V := by
  let _ : Nontrivial (G.upperInvariants X) := hn
  exact (G.upperInvariants X).subtype_injective.nontrivial

theorem factor (hc : X.IsHarishChandra) (hs : (W G X).Simple)
    (hl : Spectrum G X L) (hp : p = q+h) (hw : Window q h L)
    (hshift : r + 2*d = 1 - (p+q:ℕ)) :
    ∃ (Y : Representations.{0} G.pair) (T : Angular.Rows),
      Nonempty ((W G X).Change (W G Y) 0) ∧ T.card = q ∧ Bounded T r h ∧
      L = translateEntries (-d) (Angular.endpoints T) + string (q:ℤ) h ∧
      ∀ A : Angular.Order q, A.Presents T → Nonempty (LargeFlag G Y A r) := by
  obtain ⟨Q⟩ := G.simpleQuotient_of_nontrivial X hc (HC_nonzero hs.1)
  obtain ⟨T,ht,hb,he,hf⟩ := large_flag Q.hc Q.simple (Factor.spectrum Q hl) hp hw hshift
  obtain ⟨A,ha⟩ := order_of_card ht
  obtain ⟨F⟩ := hf A ha
  exact ⟨Q.Y,T,⟨Factor.change Q hs (F.fixed.nontrivial Q.hc)⟩,ht,hb,he,hf⟩

end Upq.Aq
