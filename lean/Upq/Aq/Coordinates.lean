import Upq.Aq.Statement
import Upq.Aq.CompactRows
import Upq.LiftCharacter
import Upq.GeneralCompact

/-! # Integral coordinates on the infinitesimal and compact characters -/

noncomputable section
open CategoryTheory ClassicalFPP

namespace Upq.Aq
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {L : Multiset ℤ} {x y : Row}

def Spectrum (G : UnitaryPair p q) (X : Representations.{0} G.pair) (L : Multiset ℤ) : Prop :=
  ∃ f : Fin (p+q) → ℤ, (List.ofFn f : Multiset ℤ) = L ∧
    G.coords.HasMatrixInfinitesimalCharacter X
      (fun i ↦ (f i : ℝ) + (1 - ((p+q : ℕ) : ℝ))/2)

theorem spectrum_iff : G.IntegralCharacter X ↔ ∃ L, Spectrum G X L := by
  constructor
  · rintro ⟨Λ,hc,h⟩
    choose z hz using shifted_iff.mp h
    let f := fun i : Fin (p+q) ↦ ((p+q : ℕ) : ℤ) - 1 - (i.val : ℤ) + z i
    refine ⟨_, f, rfl, ?_⟩
    convert hc using 1
    funext i
    rw [hz,rho]
    dsimp [f]
    push_cast
    ring
  · rintro ⟨L,f,_,hf⟩
    refine ⟨_,hf,shifted_iff.mpr ?_⟩
    intro i
    refine ⟨f i + 1 - ((p+q : ℕ) : ℤ) + i.val,?_⟩
    rw [rho]
    push_cast
    ring

theorem Spectrum.card (h : Spectrum G X L) : L.card = p+q := by
  obtain ⟨f,rfl,_⟩ := h
  simp

def Row.Label {n : ℕ} (x : Row) (α : Fin n → ℝ) : Prop :=
  ∃ a : Fin n → ℤ, List.ofFn a = x ∧ ∀ i, α i = (a i : ℝ)

def Occurs (G : UnitaryPair p q) (X : Representations.{0} G.pair) (x y : Row) : Prop :=
  ∃ μ : Dominant p q, x.Label μ.val.top ∧ y.Label μ.val.bottom ∧ G.Occurs X μ

def UpperFixed (G : UnitaryPair p q) (X : Representations.{0} G.pair) : Prop :=
  ∃ μ : Dominant p q, G.Occurs X μ ∧ ∀ i, μ.val.top i = 0

theorem Row.Label.sorted {α : Fin p → ℝ} (h : x.Label α) (ha : Antitone α) :
    x.length = p ∧ x.Decreasing := by
  obtain ⟨a,rfl,he⟩ := h
  refine ⟨List.length_ofFn, List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj hij
  rw [List.getElem_ofFn,List.getElem_ofFn]
  simp only [List.length_ofFn] at hi hj
  have h' := ha (show (⟨i,hi⟩ : Fin p) ≤ ⟨j,hj⟩ from hij.le)
  rw [he,he] at h'
  exact_mod_cast h'

theorem Occurs.rows (h : Occurs G X x y) :
    (x.length = p ∧ x.Decreasing) ∧ (y.length = q ∧ y.Decreasing) := by
  obtain ⟨μ,ha,hb,_⟩ := h
  exact ⟨ha.sorted μ.property.1,hb.sorted μ.property.2.1⟩

theorem Occurs.fixed (h : Occurs G X x y) (hz : ∀ z ∈ x, z = 0) : UpperFixed G X := by
  obtain ⟨μ,⟨a,rfl,he⟩,_,ho⟩ := h
  exact ⟨μ,ho,fun i ↦ by rw [he, hz (a i) (List.mem_ofFn.mpr ⟨i,rfl⟩), Int.cast_zero]⟩

theorem some_type (_hc : X.IsHarishChandra) (hi : X.IsIrreducible) :
    ∃ x y, Occurs G X x y := by
  let _ := hi.1
  obtain ⟨τ,hτ⟩ := exists_occurring_compactType X.coaction
  obtain ⟨μ,hμ⟩ := G.exists_label X τ
  choose a ha using μ.property.2.2.1
  choose b hb using μ.property.2.2.2
  refine ⟨_,_,μ,⟨a,rfl,ha⟩,⟨b,rfl,hb⟩,?_⟩
  rw [G.occurs_iff_space_ne_bot, hμ]
  exact Submodule.nontrivial_iff_ne_bot.mp (τ.isotypic_nontrivial_of_occurs _ hτ)

end Upq.Aq
