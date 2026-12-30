import Upq.Aq.BlockWitness
import Upq.Aq.OuterLabels
import Upq.Aq.CompactMerge
import Upq.Aq.Cyclic
import Upq.Realization

/-! # The positive exponents and the remaining tempered parameter -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*m)}
  {X V : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ} {D E : Blocks} {d : UnitaryBlockDatum p q}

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

/-- Langlands uniqueness, using the real positive characters of the
complex one-dimensional factors and the tempered parameter of the
residual unitary group (Wong–Zhang, Theorem 2.3 and `2.2, Method II). -/
axiom External.langlands (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hc' : V.IsHarishChandra) (hi' : V.IsIrreducible)
    (hd : D.Labels G X) (he : E.Labels G V) :
    Nonempty (X ≅ V) ↔ D.positive = E.positive ∧ D.tempered = E.tempered

namespace Blocks

/-! ## Compact parameters for the determinant representations -/

def detLabels (m : ℕ) (k : ℤ) : Blocks :=
  (string k m).map fun t ↦ point (2*t+1-m)

theorem compact_point (hD : D.Valid 0 m) {b : UnitaryBlock} (hb : b ∈ D) :
    b = point b.twiceContent := by
  have hz := Multiset.sum_eq_zero_iff.mp hD.1 _
    (Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
  have hv := (hD.2.2.2 b hb).1
  obtain ⟨r,s,u,t,v⟩ := b
  change r = 0 at hz
  subst r
  have h : s = 1 ∧ t = .trapezoid := by
    cases t <;> simp [UnitaryBlock.IsValid] at hv ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := h
  rw [show v = fun _ ↦ 0 from funext fun i ↦ Fin.elim0 i]
  rfl

theorem det_labels_eq (hD : D.Valid 0 m) (hs : D.Coordinates (0+m) (string M m)) :
    D = detLabels m M := by
  let f := fun z : ℝ ↦ point ⌊2*z⌋
  have he := congrArg (Multiset.map f) hs
  rw [Multiset.map_bind,Multiset.map_map] at he
  have h₁ (b : UnitaryBlock) (hb : b ∈ D) :
      (b.signedCoordinateList : Multiset ℝ).map f = {id b} := by
    rw [compact_point hD hb]
    simp [UnitaryBlock.signedCoordinateList,UnitaryBlock.content,point,f]
    rw [show 2 * ((b.twiceContent:ℝ) / 2) = b.twiceContent by ring,Int.floor_intCast]
  have h₂ (t : ℤ) : f ((t:ℝ)+(1-((0+m:ℕ):ℝ))/2) = point (2*t+1-m) := by
    unfold f
    rw [show 2 * ((t:ℝ)+(1-((0+m:ℕ):ℝ))/2) = ((2*t+1-m:ℤ):ℝ) by push_cast; ring,
      Int.floor_intCast]
  rw [Multiset.bind_congr h₁,Multiset.bind_singleton,Multiset.map_id] at he
  exact he.trans (Multiset.map_congr rfl (fun t _ ↦ h₂ t))

theorem determinant_labels (K : UnitaryPair 0 m) (hm : 0 < 0+m) (k : ℤ) :
    (detLabels m k).Labels K (DetPower.line K k) := by
  let J := [outside 0 m hm k]
  have hs : Signature J 0 m := ⟨rfl,rfl⟩
  have ha : Admissible J := List.pairwise_singleton _ _
  have he : ∀ i, exponent J i = k := by
    intro i
    have h : i = ⟨0,by simp [J]⟩ := Subsingleton.elim (α := Fin 1) _ _
    rw [h]
    simp [J,exponent,outside]
  have hx : Induces K J (DetPower.line K k) :=
    (DetPower.compact_line (.inl rfl) hs ha he).mpr ⟨Iso.refl _⟩
  have hi := DetPower.line_irreducible K k
  have hc := (External.mediocre hs ha hx hi.1).1
  have hl : entries J = string k m := by
    simp [J,outside,Column.entries,Column.size,string]
  obtain ⟨D,hD,hS⟩ := External.labels hc hi (hl ▸ hx.spectrum : Spectrum K _ (string k m))
  rwa [← det_labels_eq hD.1 hS]

/-! ## Restoring the contents of a three-part partition -/

def restore (D : Blocks) (t : ℤ) : Blocks :=
  D.map fun b ↦ { b with twiceContent := b.twiceContent + t }

def earlier (A B : Blocks) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, b.twiceContent < a.twiceContent

theorem restore_first (N m : ℕ) (M : ℤ) :
    (detLabels m M).restore (↑(N+m : ℕ)) = (highEnd N m M).map point := by
  simp only [detLabels,highEnd,string,restore,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  change point _ = point _
  congr 1
  simp only [Function.comp_apply,point]
  omega

theorem restore_last (N m : ℕ) (M : ℤ) :
    (detLabels m (-M)).restore (-(↑(N+m : ℕ))) = (lowEnd N m M).map point := by
  simp only [detLabels,lowEnd,string,restore,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  change point _ = point _
  congr 1
  simp only [Function.comp_apply,point]
  omega

theorem partition_data (hv : D.Valid p q) (hs : D.Coordinates (p+q) L)
    (hg : Gaps (p+q) M L) (m : ℕ) :
    let A := (detLabels m M).restore (↑(p+q+m : ℕ))
    let B := (detLabels m (-M)).restore (-(↑(p+q+m : ℕ)))
    A.earlier D ∧ D.earlier B ∧ A.earlier B ∧
      (A+D+B).Valid p (q+2*m) ∧ A+D+B = ends (p+q) m M + D := by
  dsimp only
  rw [restore_first,restore_last]
  obtain ⟨h₁,h₂⟩ := separated (m := m) hv hs hg
  have he : (highEnd (p+q) m M).map point + D + (lowEnd (p+q) m M).map point =
      ends (p+q) m M + D := by rw [ends,Multiset.map_add,add_right_comm]
  refine ⟨?_,?_,?_,he.symm ▸ extend_valid hv hs hg,he⟩
  · intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp ha
    exact h₁ t ht b hb
  · intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hb
    exact h₂ t ht a ha
  intro a ha b hb
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hb
  exact outer_bounds hg.1 t ht u hu

end Blocks

end Upq.Aq

end
