import Upq.Aq.MiddleCharacter
import Upq.Aq.LowerEnlargement

/-! # The good range, in integral Harish–Chandra coordinates -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open CategoryTheory

section
namespace Parabolic
open Central
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

/-- The character of the normalized coefficient is evaluated on the Levi
center in an order starting with the last block. Its shifted entries
decrease strictly on all roots of the nilradical. -/
def GoodRange (P : Parabolic G J) (Z : Representations.{0} P.pair) : Prop :=
  ∃ (μ : U P.levi →ₗ[ℂ] ℂ) (σ : Equiv.Perm (Fin (p+q))) (f : Fin (p+q) → ℤ),
    μ 1 = 1 ∧
    (∀ (a : Subalgebra.center ℂ (U P.levi)) (v : Z.V),
      lift (P.normalized Z) a.val v = μ a.val • v) ∧ Antitone (P.layout.block ∘ σ) ∧
    (∀ i j : Fin (p+q), j < i → ∀ h : P.layout.block (σ i) = P.layout.block (σ j),
      ∀ v, μ (ι (P.N.projection (P.root h.le)) * v) = 0) ∧
    (∀ i : Fin (p+q), ∀ v,
      μ (ι (P.N.projection (P.root (i := σ i) le_rfl)) * v) = highest _ f i * μ v) ∧
    ∀ i j : Fin (p+q), P.layout.block (σ i) < P.layout.block (σ j) → f j < f i

end Parabolic

variable {p q : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*p)}
  {X : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ}

/-- Separation for the positive roots of the three-block parabolic.
All three spectral groups are written in the same integral coordinates. -/
def Good (p q : ℕ) (M : ℤ) (L : Multiset ℤ) : Prop :=
  (∀ x ∈ string (M + (↑(p+q+p) : ℤ)) p, ∀ y ∈ raise p L, y < x) ∧
  (∀ y ∈ raise p L, ∀ z ∈ string (-M) p, z < y) ∧
  ∀ x ∈ string (M + (↑(p+q+p) : ℤ)) p, ∀ z ∈ string (-M) p, z < x

theorem Gaps.good (h : Gaps (p+q) M L) : Good p q M L := by
  obtain ⟨hm,hl⟩ := h
  simp only [Good,raise,Multiset.forall_mem_map_iff,mem_string]
  refine ⟨?_,?_,?_⟩
  · intro x hx t ht
    have := hl t ht
    omega
  · intro t ht z hz
    have := hl t ht
    omega
  · intro x hx z hz
    omega

namespace Relative.ProductCoordinates
variable {hn : 0 < p+q} {ha : 0 < 0+p}
  {P : Parabolic H (frame p q 0 p M hn ha)} {Z : Representations.{0} P.pair}
  (C : ProductCoordinates X Z) (g : Fin (p+q) → ℤ)

theorem outer_left (i : Fin (p+(q+2*p))) (hi : (P.layout.block i).val = 0) :
    C.s.label g i ∈ string (M + (↑(p+q+p) : ℤ)) p := by
  rw [C.s.label_out g (by omega),Layout.Numbering.label,mem_string]
  have hb := C.s.numbering.index_lt i
  have e : P.layout.block i = ⟨0,by simp [frame]⟩ := Fin.ext hi
  simp only [e] at hb ⊢
  simp [frame,Column.high,Column.size] at hb ⊢
  omega

theorem outer_right (i : Fin (p+(q+2*p))) (hi : (P.layout.block i).val = 2) :
    C.s.label g i ∈ string (-M) p := by
  rw [C.s.label_out g (by omega),Layout.Numbering.label,mem_string]
  have hb := C.s.numbering.index_lt i
  have e : P.layout.block i = ⟨2,by simp [frame]⟩ := Fin.ext hi
  simp only [e] at hb ⊢
  simp [frame,Column.high,Column.size] at hb ⊢
  omega

theorem inner_entry (i : Fin (p+(q+2*p))) (hi : (P.layout.block i).val = 1) :
    C.s.label g i ∈ raise p (List.ofFn g) := by
  obtain ⟨j,rfl⟩ := (C.s.range_val i).mpr hi
  rw [C.s.label_idx,zero_add,raise]
  exact Multiset.mem_map.mpr ⟨g j,Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩),rfl⟩

end Relative.ProductCoordinates
end

section
/-! ## The strict inequalities on the roots in the three-block induction -/

variable {p q : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*p)}
  {X : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ}

namespace Relative.ProductCoordinates
variable {hn : 0 < p+q} {ha : 0 < 0+p}
  {P : Parabolic H (frame p q 0 p M hn ha)} {Z : Representations.{0} P.pair}
  (C : ProductCoordinates X Z) (g : Fin (p+q) → ℤ)

theorem ordered (hg : Good p q M (List.ofFn g)) (i j : Fin (p+(q+2*p)))
    (hij : P.layout.block i < P.layout.block j) : C.s.label g j < C.s.label g i := by
  have hn : (P.layout.block j).val < 3 := (P.layout.block j).isLt
  by_cases h : (P.layout.block j).val = 1
  · exact hg.1 _ (C.outer_left g i (by omega)) _ (C.inner_entry g j h)
  have hj := C.outer_right g j (by omega)
  by_cases hi : (P.layout.block i).val = 0
  · exact hg.2.2 _ (C.outer_left g i hi) _ hj
  exact hg.2.1 _ (C.inner_entry g i (by omega)) _ hj

include C in
theorem goodRange (hs : Spectrum G X L) (hg : Good p q M L) : P.GoodRange Z := by
  obtain ⟨f,rfl,hf⟩ := hs
  exact ⟨C.μ f,C.s.numbering.order,C.row f,C.μ_one f,C.μ_center (Central.character_of_row hf),
    C.s.numbering.antitone,C.ordered_lower f,C.ordered_diag f,fun i j ↦ C.ordered f hg _ _⟩

end Relative.ProductCoordinates
end

end Upq.Aq

end
