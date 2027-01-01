import Upq.Aq.Parameters

/-! # The real exponents and the tempered blocks -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q r s m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {X : Representations.{0} G.pair} {M : ℤ} {L : Multiset ℤ} {D E : Blocks}

namespace Blocks

/-- The positive real exponents on the complex one-dimensional factors,
paired with their integral angular parameters. -/
def expanding (b : UnitaryBlock) : Multiset (ℤ × ℝ) :=
  (univ.filter fun i ↦ 0 < b.exponent i).val.map fun i ↦ (b.twiceContent,b.exponent i)

def remainder (b : UnitaryBlock) : UnitaryBlock :=
  ⟨b.topSize - (expanding b).card, b.bottomSize - (expanding b).card,
    b.twiceContent, b.shape, fun _ ↦ 0⟩

/-- Deleting one position in each row for every positive exponent
leaves a tempered parameter. A block of size zero is omitted. -/
def temperedPart (b : UnitaryBlock) : Blocks :=
  if 0 < (remainder b).topSize + (remainder b).bottomSize then {remainder b} else 0

def positive (D : Blocks) := D.bind expanding
def tempered (D : Blocks) := D.bind temperedPart

theorem remainder_sizes (b : UnitaryBlock) :
    (remainder b).topSize + (expanding b).card = b.topSize ∧
    (remainder b).bottomSize + (expanding b).card = b.bottomSize := by
  have h : (expanding b).card ≤ min b.topSize b.bottomSize := by
    rw [expanding,Multiset.card_map,Finset.card_val]
    exact (card_le_univ _).trans (Fintype.card_fin _).le
  simp only [remainder]
  omega

theorem tempered_valid {b c : UnitaryBlock} (hb : b.IsValid) (hc : c ∈ temperedPart b) :
    c.IsValid ∧ c.twiceContent = b.twiceContent ∧ c.shape = b.shape ∧ ∀ i, c.exponent i = 0 := by
  rw [temperedPart] at hc
  split at hc
  · rename_i h
    obtain rfl := Multiset.mem_singleton.mp hc
    refine ⟨⟨h,?_,fun _ _ _ ↦ le_rfl,fun _ ↦ le_rfl⟩,rfl,rfl,fun _ ↦ rfl⟩
    have hs := remainder_sizes b
    have he := hb.2.1
    cases e : b.shape <;> simp only [show (remainder b).shape = b.shape from rfl,e] at he ⊢ <;> omega
  exact False.elim (Multiset.notMem_zero _ hc)

theorem cancel_common (A : Blocks)
    (h : (A + D).positive = (A + E).positive ∧ (A + D).tempered = (A + E).tempered) :
    D.positive = E.positive ∧ D.tempered = E.tempered := by
  simpa only [positive,tempered,Multiset.add_bind,add_right_inj] using h

end Blocks

end Upq.Aq

end
