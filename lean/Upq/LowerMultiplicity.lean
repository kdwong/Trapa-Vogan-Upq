import Upq.CompactPairing
import Upq.LowerType

/-! # Multiplicity spaces of types trivial on the upper factor -/

noncomputable section
namespace Upq
open Angular Upq.Compact
variable {p n : ℕ} {L : Space n} {δ : Angular.Weight n}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {E : Action p n V} {F : Action p n W}

def Angular.Space.inflate (L : Space n) (p : ℕ) : Compact.Action p n L.V
  | .inr i, .inr j => L.E i j
  | _, _ => 0

/-- The upper factor acts trivially on the inflated lower type. -/
def LowerMap (L : Space n) (E : Action p n V) (T : L.V →ₗ[ℂ] V) : Prop :=
  Intertwines (L.inflate p) E T

variable {T : L.V →ₗ[ℂ] V}

theorem LowerMap.fixed (h : LowerMap L E T) (i j) (v) : E (.inl i) (.inl j) (T v) = 0 :=
  (h ⟨(.inl i,.inl j),rfl⟩ v).symm.trans (map_zero T)

theorem LowerMap.equiv (h : LowerMap L E T) (i j) (v) : E (.inr i) (.inr j) (T v) = T (L.E i j v) :=
  (h ⟨(.inr i,.inr j),rfl⟩ v).symm

theorem LowerMap.mk (fixed : ∀ i j x, E (.inl i) (.inl j) (T x) = 0)
    (equiv : ∀ i j x, E (.inr i) (.inr j) (T x) = T (L.E i j x)) : LowerMap L E T := by
  rintro ⟨⟨i|i,j|j⟩,h⟩ x
  · exact (map_zero T).trans (fixed i j x).symm
  · norm_num [sign] at h
  · norm_num [sign] at h
  · exact (equiv i j x).symm

theorem LowerMap.comp (h : LowerMap L E T) {S : V →ₗ[ℂ] W} (hs : Intertwines E F S) :
    LowerMap L F (S.comp T) := hs.comp h

theorem LowerMap.isotype (h : LowerMap L E T) (hl : L.Simple δ) (v : L.V) :
    T v ∈ Compact.isotype E (dominantLower p hl.dominant) := by
  let μ := dominantLower p hl.dominant
  obtain ⟨x,hx,hne,hk⟩ := hl.highest
  apply Intertwines.map_isotype (E := L.inflate p) h
  refine hl.mem_stable (S := Compact.isotype (L.inflate p) μ)
    (fun i j ↦ isotype_stable _ _ (.inr i) (.inr j) rfl) hne (highest_le _ _ ?_) v
  rintro (i|i) (j|j) hij
  · simp [Space.inflate,μ,dominantLower,lowerType]
  · exact False.elim hij
  · exact False.elim hij
  change i ≤ j at hij
  rcases hij.eq_or_lt with rfl|e
  · simp [Space.inflate,hx i,μ,dominantLower,lowerType]
  · simp [Space.inflate,hk i j e,e.ne]

/-- Highest weight theory for a locally finite rational representation
of GL(p) × GL(n). The cyclic module of a nonzero highest vector of weight
(0,δ) is isomorphic to the irreducible type of highest weight δ on GL(n),
with GL(p) acting trivially. -/
axiom External.lowerCopy (he : Rational E) (hl : L.Simple δ)
    (S : Submodule ℂ V) (hs : Stable E S) {x : V} (hx : x ∈ S)
    (hw : x ∈ highest E (dominantLower p hl.dominant)) (hne : x ≠ 0) :
    ∃ T : L.V →ₗ[ℂ] V, LowerMap L E T ∧ Function.Injective T ∧ ∀ v, T v ∈ S

end Upq
