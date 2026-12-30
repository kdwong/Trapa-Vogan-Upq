import Upq.Aq.Coefficients
import Upq.Aq.Cyclic
import Upq.LowerMultiplicity
import Upq.CyclicFactor

/-! # Simplicity of the invariant space in Lemma 21.2 -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}

theorem UpperFixed.occurs (hu : UpperFixed G X) :
    ∃ (γ : Angular.Weight q) (h : Antitone γ), G.Occurs X (dominantLower p h) := by
  obtain ⟨⟨⟨a,b⟩,ha,hb,hi,hj⟩,ho,he⟩ := hu
  choose γ hγ using (show ∀ j, ∃ k : ℤ, b j = (k:ℝ) from hj)
  have h : Antitone γ := by
    intro i j hij
    exact (Int.cast_le (R := ℝ)).mp (by rw [← hγ,← hγ]; exact hb hij)
  have ea : a = 0 := funext he
  have eb : b = fun j ↦ (γ j : ℝ) := funext hγ
  subst a b
  exact ⟨γ,h,ho⟩

def ContainsLower (G : UnitaryPair p q) (X : Representations.{0} G.pair) (γ : Angular.Weight q) : Prop :=
  ∃ M : Space q, M.Simple γ ∧ ∃ S : M.V →ₗ[ℂ] (W G X).V, S ≠ 0 ∧ S ∈ M.intertwiners (W G X).D

theorem ContainsLower.nontrivial {γ : Angular.Weight q} (h : ContainsLower G X γ) :
    Nontrivial (W G X).V := by
  obtain ⟨_,_,_,hs,_⟩ := h
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hs
  exact nontrivial_of_ne _ _ hx

theorem containsLower_iff {γ : Angular.Weight q} (hc : X.IsHarishChandra) :
    ContainsLower G X γ ↔ ∃ h : Antitone γ, G.Occurs X (dominantLower p h) := by
  constructor
  · rintro ⟨L,hL,S,hS,he⟩
    let j : (W G X).V →ₗ[ℂ] X.V := (G.upperInvariants X).subtype
    have hl : LowerMap L (G.units X) (j.comp S) := by
      refine LowerMap.mk (fun i k x ↦ (S x).property i k) ?_
      intro i k x
      exact congrArg Subtype.val (he (i,k) x).symm
    refine ⟨hL.dominant,?_⟩
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hS
    apply G.occurs_of_mem_space X _ (show j (S x) ≠ 0 from fun he ↦ hx (Subtype.ext he))
    rw [G.space_eq X hc]
    exact hl.isotype hL x
  rintro ⟨h,ho⟩
  obtain ⟨L,hL⟩ := Space.External.simple h
  obtain ⟨v,hv,hne⟩ := (G.occurs_iff_highest X hc _).mp ho
  obtain ⟨T,ht,hi,_⟩ := Upq.External.lowerCopy (G.rational X hc) hL ⊤
    (fun _ _ _ _ _ ↦ Submodule.mem_top) (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ X.V)) hv hne
  let S : L.V →ₗ[ℂ] (W G X).V := T.codRestrict _ (fun x i j ↦ ht.fixed i j x)
  refine ⟨L,hL,S,?_,fun ij x ↦ Subtype.ext (ht.equiv ij.1 ij.2 x).symm⟩
  intro hz
  obtain ⟨u,_,hu,_⟩ := hL.highest
  apply hu
  apply hi
  exact (congrArg Subtype.val (LinearMap.congr_fun hz u)).trans (map_zero T).symm

theorem UpperFixed.nontrivial (hu : UpperFixed G X) (hc : X.IsHarishChandra) :
    Nontrivial (W G X).V := by
  obtain ⟨γ,h,ho⟩ := hu.occurs
  exact ((containsLower_iff (γ := γ) hc).mpr ⟨h,ho⟩).nontrivial

theorem simple (_hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hn : Nontrivial (W G X).V) : (W G X).Simple := by
  refine ⟨hn,?_⟩
  intro S hs hne
  let j : (W G X).V →ₗ[ℂ] X.V := (G.upperInvariants X).subtype
  have hj : Function.Injective (Submodule.map j) :=
    Submodule.map_injective_of_injective (f := j) Subtype.val_injective
  have hn' : S.map j ≠ ⊥ := (hj.ne hne).trans_eq (Submodule.map_bot j)
  have hle : S.map j ≤ G.upperInvariants X := Submodule.map_subtype_le _ _
  have hst : Kernel.CoefficientsStable (G.units X) (S.map j) := by
    constructor
    · rintro i k _ ⟨x,hx,rfl⟩
      exact ⟨_,hs.1 i k x hx,rfl⟩
    · rintro i k _ ⟨x,hx,rfl⟩
      have hm := S.neg_mem (hs.2 (offset p q) i k x hx)
      rw [W_at_offset,neg_neg] at hm
      exact ⟨_,hm,rfl⟩
  exact hj ((G.upper_irreducible X hi hle hn' hst).trans (Submodule.map_subtype_top _).symm)

end Upq.Aq
