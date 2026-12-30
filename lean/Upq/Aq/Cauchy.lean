import Upq.Aq.Coordinates
import Upq.Aq.RowWindows
import Upq.Schur

/-! # The two Cauchy factors in the upper row in Section 30

The left partition is recorded in its ordinary order. The right
partition is recorded as the highest weight of its dual. -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq

variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {x y l r : Row}

def Row.Partitions (l r : Row) (p : ℕ) : Prop :=
  l.length = p ∧ r.length = p ∧ l.Upper 0 ∧ r.Lower 0

def singleRow (q : ℕ) (a : Fin p → ℤ) (ha : Antitone a) : Dominant p q :=
  ⟨⟨fun i ↦ a i, fun _ ↦ 0⟩, fun i j h ↦ Int.cast_le.mpr (ha h), fun _ _ _ ↦ le_rfl,
    fun i ↦ ⟨a i,rfl⟩, fun _ ↦ ⟨0,by simp⟩⟩

/-- The contribution at (x,y) after compact tensor adjunction.
The two exterior labels contribute the two upper Schur factors on
the side of x. The lower row y is unchanged. -/
def Cauchy (G : UnitaryPair p q) (X : Representations.{0} G.pair) (x y l r : Row) : Prop :=
  Row.Partitions l r p ∧
  ∃ ξ α β δ μ : Dominant p q,
    x.Label ξ.val.top ∧ y.Label ξ.val.bottom ∧
    l.Label α.val.top ∧ (∀ j, α.val.bottom j = 0) ∧
    r.Label β.val.top ∧ (∀ j, β.val.bottom j = 0) ∧
    0 < G.tensorMultiplicity α β δ ∧ 0 < G.tensorMultiplicity ξ δ μ ∧ G.Occurs X μ

theorem Row.Label.decreasing {a : Fin p → ℤ} (h : Antitone a) :
    Row.Decreasing (List.ofFn a) := by
  have hl : Row.Label (List.ofFn a) (fun i ↦ (a i : ℝ)) := ⟨a,rfl,fun _ ↦ rfl⟩
  exact (hl.sorted (fun _ _ he ↦ Int.cast_le.mpr (h he))).2

theorem Cauchy.cartan {μ ξ : Dominant p q} (ho : G.Occurs X μ)
    (hx : x.Label ξ.val.top) (hy : y.Label ξ.val.bottom)
    {a b : Fin p → ℤ} (ha : Antitone a) (hb : Antitone b)
    (hpos : ∀ i, 0 ≤ a i) (hneg : ∀ i, b i ≤ 0)
    (he : ∀ i, μ.val.top i = ξ.val.top i + ((a i + b i : ℤ) : ℝ))
    (he' : ∀ j, μ.val.bottom j = ξ.val.bottom j) :
    Cauchy G X x y (List.ofFn a) (List.ofFn b) := by
  let α := singleRow q a ha
  let β := singleRow q b hb
  let δ := singleRow q (fun i ↦ a i + b i) (fun _ _ h ↦ add_le_add (ha h) (hb h))
  refine ⟨⟨List.length_ofFn,List.length_ofFn,⟨Row.Label.decreasing ha,?_⟩,
    ⟨Row.Label.decreasing hb,?_⟩⟩,ξ,α,β,δ,μ,hx,hy,⟨a,rfl,fun _ ↦ rfl⟩,
      fun _ ↦ rfl,⟨b,rfl,fun _ ↦ rfl⟩,fun _ ↦ rfl,?_,?_,ho⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact hpos i
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    simpa using hneg i
  · rw [(Upq.External.cartanProduct G α β).2 δ]
    · exact Nat.zero_lt_one
    · intro i
      cases i <;> simp [entry,α,β,δ,singleRow]
  · rw [(Upq.External.cartanProduct G ξ δ).2 μ]
    · exact Nat.zero_lt_one
    · rintro (i|j)
      · exact he i
      · simpa [entry,δ,singleRow] using he' j

theorem Occurs.constant (h : Occurs G X x y) :
    Cauchy G X x y (List.replicate p 0) (List.replicate p 0) := by
  obtain ⟨μ,hx,hy,ho⟩ := h
  simpa using Cauchy.cartan (a := fun _ ↦ 0) (b := fun _ ↦ 0) (ξ := μ)
    ho hx hy antitone_const antitone_const (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by simp) (fun _ ↦ rfl)

theorem Occurs.cancel (h : Occurs G X x y) :
    ∃ l r, Cauchy G X (List.replicate p 0) y l r := by
  obtain ⟨μ,⟨a,rfl,he⟩,hy,ho⟩ := h
  have ha : Antitone a := by
    intro i j hij
    have h := μ.property.1 hij
    rw [he,he] at h
    exact Int.cast_le.mp h
  let ξ : Dominant p q := ⟨⟨fun _ ↦ 0, μ.val.bottom⟩,antitone_const,μ.property.2.1,
    fun _ ↦ ⟨0,by simp⟩,μ.property.2.2.2⟩
  have hz : Row.Label (List.replicate p 0) ξ.val.top :=
    ⟨fun _ ↦ 0,by simp,fun i ↦ by simp [ξ]⟩
  refine ⟨_,_,Cauchy.cartan (a := fun i ↦ max (a i) 0) (b := fun i ↦ min (a i) 0) (ξ := ξ)
    ho hz hy (fun _ _ h ↦ max_le_max (ha h) le_rfl) (fun _ _ h ↦ min_le_min (ha h) le_rfl)
    (fun i ↦ le_max_right _ _) (fun i ↦ min_le_right _ _) ?_ (fun _ ↦ rfl)⟩
  intro i
  rw [he,max_add_min,add_zero]
  exact (zero_add _).symm

end Upq.Aq
