import Upq.Aq.Descend
import Upq.Aq.Standard
import Upq.Aq.CoinducedAction

/-! # Complementary ideals of the compact Lie algebra -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open Rows

namespace RowProjection
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => compactLie G
local notation "𝓘" => Fin (p+q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

section
/-! ## Differential of row projection on the compact coordinate group -/

variable (P : Parabolic G J)

def inOneBlock : Prop := ∀ i j : 𝓘, p ≤ i.val → p ≤ j.val →
  P.layout.block i = P.layout.block j

theorem top_kill (i j) (h : P.layout.block i ≠ P.layout.block j) :
    mapRows true G P.N.compact.coordinate (G.coords.compactCoordinateMatrix i j) = 0 := by
  rw [apply_entry]
  split
  · exact P.realized.off i j h
  · rw [Matrix.one_apply,if_neg (fun e ↦ h (congrArg P.layout.block e))]

private theorem bottom_entry (hc : inOneBlock P) (i j : 𝓘) (h : P.layout.block i ≠ P.layout.block j)
    (hi : keep p false i) : ¬ (i.val < p ↔ j.val < p) :=
  fun e ↦ h (hc i j (not_lt.mp (fun hx ↦ Bool.false_ne_true (hi.mp hx)))
    (not_lt.mp (fun hx ↦ Bool.false_ne_true (hi.mp (e.mpr hx)))))

theorem bot_kill (hc : inOneBlock P) (i j) (h : P.layout.block i ≠ P.layout.block j) :
    mapRows false G (BialgHom.id ℂ (𝒜)) (G.coords.compactCoordinateMatrix i j) = 0 := by
  rw [apply_entry]
  split
  · exact Rows.unitary G i j (bottom_entry P hc i j h ‹_›)
  · rw [Matrix.one_apply,if_neg (fun e ↦ h (congrArg P.layout.block e))]

theorem below (hc : inOneBlock P) (x : 𝔨) : lie false G x ∈ P.compactLevi := by
  apply (P.mem_compactLevi _).mpr
  rw [P.levi_entries]
  intro i j h
  rw [entry_lie]
  split
  · exact (compact_iff G x.val).mp x.property i j (bottom_entry P hc i j h ‹_›)
  · rfl

variable (b : Bool) (c : (ℂ ⊗[ℝ] G.A₀) →ₐc[ℂ] B)
    (h : ∀ i j, P.layout.block i ≠ P.layout.block j →
      mapRows b G c (G.coords.compactCoordinateMatrix i j) = 0)

theorem diff (x : 𝔨) (D : AlgebraicGroupLieAlgebra ℂ B)
    (hx : ∀ i j, G.coords.lie x.val i j = tangentFunctional B D (c (G.coords.compactCoordinateMatrix i j))) :
    lie b G x = P.compactAtLevi.inclusion (coordinateTangentMap (through P b c h) D) := by
  apply Subtype.ext
  apply G.coords.lie.injective
  ext i j
  change G.coords.lie (lie b G x).val i j = G.coords.lie
    (P.compactAtLevi.inclusion (coordinateTangentMap (through P b c h) D)).val i j
  rw [entry_lie,hx,tangent,coordinateTangentMap_functional,LinearMap.comp_apply]
  change _ = tangentFunctional B D (through P b c h
    (P.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)))
  rw [through_entry,tangent_entry]
  rfl

def upper : PairMap P.compactAtLevi P.compactAtLevi where
  coordinate := through P true _ (top_kill P)
  lie := lie true G
  compatibility D := diff P true _ (top_kill P) _ D (tangent P D)

def lower (hc : inOneBlock P) : PairMap (Rows.pair G) P.compactAtLevi where
  coordinate := through P false _ (bot_kill P hc)
  lie := lie false G
  compatibility D := diff P false _ (bot_kill P hc) _ D (MatrixPair.tangent G D)
end

/-! ## The compact factorization for an upper enlargement -/

variable (P : Parabolic G J)

theorem complement (x : 𝔨) : lie true G x + lie false G x = x := by
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie ((lie true G x).val + (lie false G x).val) = G.coords.lie x.val
  rw [map_add]
  ext i j
  rw [Matrix.add_apply,entry_lie,entry_lie]
  by_cases he : i.val < p <;> simp [keep,he]

theorem disjoint (b : Bool) (x : 𝔨) : lie b G (lie (!b) G x) = 0 := by
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie (lie b G _).val = G.coords.lie 0
  rw [map_zero]
  ext i j
  rw [entry_lie,entry_lie]
  cases b <;> by_cases he : i.val < p <;> simp [keep,he]

def split (hc : inOneBlock P) : SplitPair (Rows.pair G) P.compactAtLevi where
  p := full G
  m := levi P
  res := P.compactRestriction
  a := upper P
  b := lower P hc
  add := complement
  ab := disjoint true
  ba := disjoint false

def factor (hc : inOneBlock P) : UpperFactor P where
  S := split P hc
  compat := rfl
  fix := fixes
  span := span
  below := below P hc

end RowProjection

namespace Relative
open Rows
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {s : Middle e hn hm P.layout} (r : Sorting s)

include r in
theorem Sorting.one_block : RowProjection.inOneBlock P := by
  intro i j hi hj
  obtain ⟨a,rfl⟩ := second_range.mpr hi
  obtain ⟨b,rfl⟩ := second_range.mpr hj
  exact Fin.ext ((r.bot_mid s a).trans (r.bot_mid s b).symm)

def Sorting.factor := RowProjection.factor P r.one_block

end Relative

end Upq.Aq

end
