import Upq.OscillatorFinite
import Upq.OscillatorHowe
import Upq.CompactJointTops

/-! # Minimum degrees in a quotient of the oscillator representation -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open Upq.Compact PolynomialSpace Submodule
namespace Stage.Actions
variable {F : Stage S r s} (A : F.Actions)

/-- Every nonzero equivariant image of a rational compact module contains
the nonzero image of a highest vector. -/
private theorem image_top {p q : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    {E : Compact.Action p q V} {H : Compact.Action p q U}
    {C : Submodule ℂ V} {f : V →ₗ[ℂ] U}
    (hr : Rational E) (hs : Stable E C) (he : Compact.Intertwines E H f)
    (hn : ¬ C ≤ LinearMap.ker f) :
    ∃ (μ : Dominant p q) (u : V), u ∈ C ∧ u ∈ highest E μ ∧ f u ≠ 0 := by
  by_contra! h
  apply hn
  apply Split.le_of_tops hr hs
  · intro i j hij u hu
    rw [LinearMap.mem_ker,he ⟨(i,j),hij⟩,LinearMap.mem_ker.mp hu,map_zero]
  exact fun μ u hu hv ↦ LinearMap.mem_ker.mpr (h μ u hu hv)

theorem quotient_top (ha : A.Unitary) (hg : A.GeneratesSource a b)
    (Y : F.J.G.SimpleQuotient F.J.lift) (μ : D.Weight) (hm : D.G.Occurs D.X μ) :
    ∃ η : Dominant r s, F.J.G.Occurs Y.Y η ∧
    (F.E.poly.grade (degree a b μ.val) ⊓ highest F.E.poly.E η) ⊓ highest A.U μ ≠ ⊥ := by
  obtain ⟨x,hx,hn⟩ := (D.G.occurs_iff_highest D.X D.hc μ).mp hm
  let C := F.E.poly.grade (degree a b μ.val) ⊓ highest A.U μ
  have hs : Stable F.E.poly.E C := by
    intro i j hij u hu
    have hh : Compact.Intertwines A.U A.U (F.E.poly.E i j) := by
      rintro ⟨⟨k,l⟩,hkl⟩ v
      exact (ha.commute k l hkl ⟨(i,j),hij⟩ v).symm
    exact ⟨F.E.poly.stable _ i j hij u hu.1,hh.map_highest hu.2⟩
  have he := Y.intertwines.comp (eval_intertwines (F := F) x)
  have hk : ¬ C ≤ LinearMap.ker (Y.map.comp (eval (F := F) x)) := by
    intro h
    let _ := Y.simple.1
    exact (LinearMap.ne_zero_of_surjective Y.onto) (LinearMap.ker_eq_top.mp
      (hg μ x hx hn _ Y.ker_stable (fun _ hu ↦ h hu)))
  obtain ⟨η,u,hu,ht,hv⟩ := image_top F.E.poly.rational hs he hk
  refine ⟨η,(F.J.G.occurs_iff_highest _ Y.hc η).mpr ⟨_,he.map_highest ht,hv⟩,
    (Submodule.ne_bot_iff _).mpr ⟨u,⟨⟨hu.1,ht⟩,hu.2⟩,?_⟩⟩
  exact fun h ↦ hv (by rw [h,map_zero])

theorem source_top (ha : A.Unitary) (hg : A.Generated)
    (Y : F.J.G.SimpleQuotient F.J.lift) (η : Dominant r s) (hy : F.J.G.Occurs Y.Y η) :
    ∃ ν : D.Weight, D.G.Occurs D.X ν ∧
      F.E.poly.grade (degree 0 (D.q-D.p) η.val) ⊓ highest A.U ν ≠ ⊥ := by
  obtain ⟨y,hy,hn⟩ := (F.J.G.occurs_iff_highest _ Y.hc η).mp hy
  obtain ⟨v,hv,rfl⟩ := Y.lift_highest hy
  obtain ⟨w,hw,rfl⟩ := A.onto hg η hv
  have hw' : F.ι w ∈ F.tensors (F.E.poly.initial η) ⊓ F.fixedSpace := by
    rw [← Unitary.harmonic_eq]
    exact ⟨w,hw,rfl⟩
  have hk : ¬ F.E.poly.initial η ≤ LinearMap.ker (F.E.contraction (F.ι w)) := by
    intro h
    have hz := F.on_tensors ha.positive hw'.1 (fun _ hu ↦ LinearMap.mem_ker.mp (h hu))
    exact hn (by rw [LinearMap.comp_apply,hz,map_zero,map_zero])
  have he := (ha.fixed_iff _).mp hw'.2
  obtain ⟨ν,u,hu,ht,hv⟩ := image_top A.rational (ha.first_stable η) he hk
  refine ⟨ν,(D.G.occurs_iff_highest D.X D.hc ν).mpr ⟨_,he.map_highest ht,hv⟩,
    (Submodule.ne_bot_iff _).mpr ⟨u,⟨hu.1,ht⟩,?_⟩⟩
  exact fun h ↦ hv (by rw [h,map_zero])

/-- In every simple quotient a source type of least degree has a
joint highest vector with a target type of the same least degree. -/
theorem howe (ha : A.Unitary) (hg : A.Generated) (ht : A.GeneratesSource a b)
    (hl : A.Lower a b) (Y : F.J.G.SimpleQuotient F.J.lift) (μ : D.Weight)
    (hμ : D.G.Occurs D.X μ) (hm : ∀ ν, D.G.Occurs D.X ν → degree a b μ.val ≤ degree a b ν.val) :
    ∃ η : Dominant r s, F.J.G.Occurs Y.Y η ∧ degree 0 (D.q-D.p) η.val = degree a b μ.val ∧
      F.E.poly.initial η ⊓ highest A.U μ ≠ ⊥ ∧
      ∀ κ, F.J.G.Occurs Y.Y κ → degree a b μ.val ≤ degree 0 (D.q-D.p) κ.val := by
  have hmin (κ) (hk : F.J.G.Occurs Y.Y κ) : degree a b μ.val ≤ degree 0 (D.q-D.p) κ.val := by
    obtain ⟨ν,hν,hv⟩ := A.source_top ha hg Y κ hk
    exact (hm ν hν).trans (hl ν _ hv)
  obtain ⟨η,hy,hu⟩ := A.quotient_top ha ht Y μ hμ
  obtain ⟨u,⟨⟨hd,he⟩,_⟩,hn⟩ := (Submodule.ne_bot_iff _).mp hu
  have hle := F.E.poly.degree_le (η := η.val) hd
    (fun i ↦ by simpa using he i i (by cases i <;> exact le_rfl)) hn
  have heq := hle.antisymm (hmin η hy)
  refine ⟨η,hy,heq,?_,hmin⟩
  unfold PolynomialSpace.initial
  rwa [heq]

theorem duality (hr : D.p+D.q ≤ r) (hs : D.p+D.q ≤ s)
    (hc : ∀ Q, A.Cauchy a b Q) (hl : A.Lower a b)
    (hf : ∀ η : Dominant r s, highest F.E.poly.E η ≠ ⊥ → Fits D.p D.q η.val)
    (ha : A.Unitary) (hg : A.Generated) (hs' : A.GeneratesSource a b)
    (ht : F.J.Transfer a b) : (F.fock a b).Duality := by
  refine ⟨?_,F.character hr ht⟩
  intro Y μ hμ hm
  obtain ⟨η,hy,heq,hu,_⟩ := A.howe ha hg hs' hl Y μ hμ hm
  obtain ⟨u,⟨⟨hd,he⟩,hx⟩,hn⟩ := (Submodule.ne_bot_iff _).mp hu
  obtain ⟨Q,rfl⟩ := (hf η ((Submodule.ne_bot_iff _).mpr ⟨u,he,hn⟩)).shape hr hs
  obtain ⟨hfin,hc'⟩ := (hc Q).multiplicity μ
  let : Nontrivial (A.jointTop Q μ) :=
    nontrivial_of_ne (⟨u,⟨hd,he⟩,hx⟩ : A.jointTop Q μ) 0 (fun h ↦ hn (congrArg Subtype.val h))
  have hp : 0 < Q.multiplicity D.G a b μ := hc' ▸ Module.finrank_pos
  rw [← Shape.unique_first D.G hr hs hp heq.le]
  exact hy

end Stage.Actions
end Upq.Oscillator
end
