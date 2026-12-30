import Upq.Aq.CompactMaximum
import Upq.Aq.Stages
import Upq.Aq.CompactMerge
import Upq.Aq.WeaklyFair

/-! # Single-coordinate blocks for a compact unitary group -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open CategoryTheory Rows

namespace CompactFlag

section
variable (a : Fin p → ℤ) (b : Fin q → ℤ)
local notation "𝓘" => Fin (p+q)

def weight (i : 𝓘) : ℤ := Sum.elim a b (finSumFinEquiv.symm i)

def one (i : 𝓘) : Column :=
  let u := weight a b i + (↑(p+q-(i.val+1) : ℕ) : ℤ)
  Sum.elim (fun _ : Fin p ↦ outside 1 0 (by decide) u)
    (fun _ : Fin q ↦ outside 0 1 (by decide) u) (finSumFinEquiv.symm i)

def blocks : Columns := List.ofFn (one a b)

def idx : 𝓘 ≃ Fin (blocks a b).length := finCongr (by simp [blocks])

theorem entry (i : 𝓘) : (blocks a b)[idx a b i] = one a b i := by
  simp [blocks,idx]
  rfl

theorem size (c : Column) (hc : c ∈ blocks a b) : c.size = 1 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  unfold one
  cases finSumFinEquiv.symm i <;> rfl

def flag : Layout (blocks a b) p q := by
  refine ⟨fun i ↦ idx a b (first q i),fun i ↦ idx a b (second p i),?_,?_⟩
  all_goals
    intro k
    obtain ⟨j,rfl⟩ := (idx a b).surjective k
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> rw [entry] <;>
      simp only [first,second,Equiv.apply_eq_iff_eq,one,Equiv.symm_apply_apply] <;>
      simp [outside,Finset.filter_eq']

theorem signature : Signature (blocks a b) p q := (flag a b).signature

theorem block (i) : (flag a b).block i = idx a b i := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp only [Layout.block,Equiv.symm_apply_apply] <;> rfl

theorem exp (i : 𝓘) : exponent (blocks a b) (idx a b i) = weight a b i := by
  have hr (L : Columns) (hs : L ⊆ blocks a b) : rank L = L.length := by
    have he : L.map Column.size = L.map (fun _ ↦ 1) :=
      List.map_congr_left fun c hc ↦ size a b c (hs hc)
    simp [rank,he]
  rw [exponent,entry,hr _ (List.drop_subset _ _),List.length_drop]
  have h : (one a b i).low = weight a b i + (↑(p+q-(i.val+1) : ℕ) : ℤ) := by
    unfold one
    cases finSumFinEquiv.symm i <;> rfl
  rw [h]
  rw [show (idx a b i).val = i.val from rfl,show (blocks a b).length = p+q from List.length_ofFn]
  exact add_sub_cancel_right _ _

theorem dominant (hk : p = 0 ∨ q = 0) (ha : Antitone a) (hb : Antitone b) :
    Antitone (exponent (blocks a b)) := by
  intro i j hij
  obtain ⟨u,rfl⟩ := (idx a b).surjective i
  obtain ⟨v,rfl⟩ := (idx a b).surjective j
  rw [exp,exp]
  change u.val ≤ v.val at hij
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective v
  rcases u with u | u <;> rcases v with v | v <;> simp [weight]
  · exact ha hij
  · have := u.isLt; have := v.isLt; omega
  · have := u.isLt; have := v.isLt; omega
  · apply hb
    simpa only [Fin.le_def,finSumFinEquiv_apply_right,Fin.val_natAdd,
      Nat.add_le_add_iff_left] using hij

theorem traces (x : UnitaryMatrixLie p q) :
    (flag a b).traces x =
      (∑ i, (a i : ℂ) * x (first q i) (first q i)) +
      (∑ i, (b i : ℂ) * x (second p i) (second p i)) := by
  rw [Layout.traces,← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp only [block,exp,weight,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
end

section
/-! ## The compact restriction and its highest line -/

variable {X : Representations.{0} G.pair} {μ : Dominant p q}
local notation "𝓘" => Fin (p+q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀


theorem vector (hk : p = 0 ∨ q = 0) (hi : X.IsIrreducible) (ho : G.Occurs X μ) :
    Realizes G (G.rep μ) (G.pair.compactRestrictionFunctor.obj X) ∧
      ∃ v : X.V, v ≠ 0 ∧ ∀ x : G.g,
        (∀ i j, i ≠ j → G.coords.lie x i j = 0) →
        X.action x v = highestWeight μ (G.coords.lie x).diag • v := by
  refine ⟨?_,G.compact_eigenvector X ho⟩
  obtain ⟨f,hf⟩ := ho
  let := (G.rep μ).action
  let := X.coaction
  refine ⟨f.toLinearMap,?_,?_⟩
  · change Function.Surjective f.toLinearMap
    rw [← LinearMap.range_eq_top,← Hom.range_toSubmodule,TauCeti.Subcomodule.toSubmodule_eq_top]
    refine (G.simple_of_surjective X hi (G.compact_inclusion_surjective hk) f.range).resolve_left
      fun h ↦ hf ?_
    rw [← LinearMap.range_eq_bot,← Hom.range_toSubmodule,TauCeti.Subcomodule.toSubmodule_eq_bot]
    exact h
  intro D v
  change X.action (G.pair.inclusion D) (f v) = _
  rw [X.differential]
  exact differential_natural D f v
end

end CompactFlag

section
/-! ## Compact Borel–Weil in the normalized middle degree -/

namespace CompactFlag
variable {X : Representations.{0} G.pair} {μ : Dominant p q}
local notation "𝓘" => Fin (p+q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

variable {a : Fin p → ℤ} {b : Fin q → ℤ}
variable (P : Parabolic G (blocks a b))

theorem ordered (hP : P.layout = flag a b) :
    Rows.Ordered (p := p) (q := q) (P.weights Parabolic.slope) := by
  constructor
  · intro i j hij
    simp only [Parabolic.weights,hP,block,Parabolic.slope,Int.cast_neg,Int.cast_natCast,
      Complex.neg_re,Complex.natCast_re,neg_le_neg_iff,Nat.cast_le]
    exact hij
  · intro i j hij
    simp only [Parabolic.weights,hP,block,Parabolic.slope,Int.cast_neg,Int.cast_natCast,
      Complex.neg_re,Complex.natCast_re,neg_le_neg_iff,Nat.cast_le]
    change p + i.val ≤ p + j.val
    exact Nat.add_le_add_left hij _

theorem charge (ha : ∀ i, μ.val.top i = (a i:ℝ)) (hb : ∀ i, μ.val.bottom i = (b i:ℝ))
    (x : UnitaryMatrixLie p q) : (flag a b).traces x = highestWeight μ x.diag := by
  simp only [traces,highestWeight,ha,hb,Matrix.diag_apply,Complex.ofReal_intCast]

theorem induced (hk : p = 0 ∨ q = 0) (hi : X.IsIrreducible) (ho : G.Occurs X μ)
    (ha : ∀ i, μ.val.top i = (a i:ℝ)) (hb : ∀ i, μ.val.bottom i = (b i:ℝ))
    (had : Admissible (blocks a b)) :
    Induces G (blocks a b) X := by
  obtain ⟨hT,v,hv,hx⟩ := vector hk hi ho
  let : FiniteDimensional ℂ X.V := hT.finite
  obtain ⟨_,_,_,⟨L⟩⟩ := (flag a b).exists_realized G
  let Q := L.parabolic
  have hQ : Q.layout = flag a b := rfl
  refine ⟨Q,L.line,L.character,Q.compact_iso hk (signature a b) had L.character hi
    ⟨v,hv,?_⟩ ?_⟩
  · intro x
    rw [hQ,charge ha hb]
    apply hx
    intro i j hij
    apply (Q.levi_entries x.val).mp x.property
    rw [hQ,block,block]
    exact fun he ↦ hij ((idx a b).injective he)
  · have he : Q.chargeWeight Parabolic.slope = highestWeight μ (Q.weights Parabolic.slope) := by
      rw [Parabolic.chargeWeight,hQ,charge ha hb,Matrix.diag_diagonal]
    rw [he]
    exact hT.ordered _ (ordered Q hQ)

end CompactFlag

variable {X : Representations.{0} G.pair}

theorem borelWeil (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hk : p = 0 ∨ q = 0) :
    ∃ J : Columns, Signature J p q ∧ (∀ c ∈ J, c.size = 1) ∧
      Antitone (exponent J) ∧ Induces G J X := by
  obtain ⟨_,_,μ,⟨a,_,ha⟩,⟨b,_,hb⟩,ho⟩ := some_type (G := G) hc hi
  have ht : Antitone (exponent (CompactFlag.blocks a b)) := by
    refine CompactFlag.dominant a b hk ?_ ?_
    · intro i j hij
      have h := μ.property.1 hij
      rw [ha,ha] at h
      exact_mod_cast h
    · intro i j hij
      have h := μ.property.2.1 hij
      rw [hb,hb] at h
      exact_mod_cast h
  exact ⟨_,CompactFlag.signature a b,CompactFlag.size a b,ht,
    CompactFlag.induced hk hi ho ha hb (compact_flag_fair _ (CompactFlag.size a b) ht).admissible⟩

theorem compact (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hk : p = 0 ∨ q = 0) :
    Presentation G X := by
  obtain ⟨J,hs,h,ha,hm⟩ := borelWeil (G := G) hc hi hk
  exact ⟨hi.1,J,hs,compact_flag_fair J h ha,hm⟩

theorem compact_iff (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hk : p = 0 ∨ q = 0) :
    X.IsUnitarizable G.context.conjugation ↔ Presentation G X :=
  ⟨fun _ ↦ compact hc hi hk, Presentation.unitary⟩
end

end Upq.Aq

end
