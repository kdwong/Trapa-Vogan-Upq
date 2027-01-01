import Upq.Aq.TensorSlices

/-! # Simultaneous evaluation for the factors of a Levi subgroup -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Function
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}

/-- A choice of coordinates on the factors of the block diagonal Levi. -/
structure Factors {I : Columns} (P : Parabolic G I) where
  r : Fin I.length → ℕ
  s : Fin I.length → ℕ
  K : ∀ i, UnitaryPair (r i) (s i)
  u : ∀ i, Nest.Within P.layout i (r i) (s i)
  upper : ∀ i, I[i].r = r i
  lower : ∀ i, I[i].s = s i

namespace Factors
variable (F : Factors P)

abbrev Modules := ∀ i, Representations.{0} (F.K i).pair
abbrev Site (i : Fin I.length) := Fin (F.r i + F.s i) × Fin (F.r i + F.s i)
abbrev Vectors (T : F.Modules) := ∀ i, (T i).V
abbrev Tensor (T : F.Modules) := ⨂[ℂ] i, (T i).V
abbrev small (T : F.Modules) (i) := Multiplicity.small (F.K i) (T i)
abbrev large (Z : Representations.{0} P.pair) (i) := Multiplicity.large (F.u i) Z

/-- The action on the i-th variable is the action of the i-th factor. -/
def Rule (T : F.Modules) (Z : Representations.{0} P.pair) (f : F.Vectors T → Z.V)
    (i : Fin I.length) : Prop :=
  ∀ x a, f (update x i (F.small T i a (x i))) = F.large Z i a (f x)

def Separate (T : F.Modules) (Z : Representations.{0} P.pair) (f : F.Vectors T → Z.V)
    (i : Fin I.length) : Prop :=
  ∀ x, ∃ g : (T i).V →ₗ[ℂ] Z.V, ∀ y, f (update x i y) = g y

def Full (T : F.Modules) (Z : Representations.{0} P.pair) : Prop :=
  ∀ i, Bijective (Multiplicity.evaluation (F.u i) (F.K i) (T i) Z)

variable {F} {T : F.Modules} {Z : Representations.{0} P.pair}

/-- Choose a nonzero multilinear map on the indicated factors, constant
in the other variables. -/
theorem Full.on_subset (H : F.Full T Z) (hn : Nontrivial Z.V) (s : Finset (Fin I.length)) :
    ∃ (f : F.Vectors T → Z.V) (v : F.Vectors T), f v ≠ 0 ∧
      (∀ i ∈ s, F.Separate T Z f i ∧ F.Rule T Z f i) ∧
      (∀ i ∉ s, ∀ x y, f (update x i y) = f x) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := exists_ne (0 : Z.V)
    exact ⟨fun _ ↦ z,fun _ ↦ 0,hz,by simp,fun _ _ _ _ ↦ rfl⟩
  | @insert i s hi ih =>
    obtain ⟨f,v,hv,hf,hc⟩ := ih
    obtain ⟨b,hb,hb'⟩ := Multiplicity.partial_evaluation hv (H i)
    have hex : ∃ y, (b (f v)).val y ≠ 0 := by
      by_contra! h
      exact hb (Subtype.ext (LinearMap.ext h))
    obtain ⟨y,hy⟩ := hex
    let g (x : F.Vectors T) := (b (f x)).val (x i)
    refine ⟨g,update v i y,?_,?_,?_⟩
    · unfold g
      rwa [hc i hi,update_self]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · constructor
        · intro x
          exact ⟨(b (f x)).val,fun z ↦ by simp only [g,hc _ hi,update_self]⟩
        intro x a
        unfold g
        rw [hc _ hi,update_self]
        exact (b (f x)).property a _
      have h : i ≠ j := fun e ↦ hi (e.symm ▸ hj)
      obtain ⟨hl,hr⟩ := hf j hj
      constructor
      · intro x
        obtain ⟨l,he⟩ := hl x
        let ev := (LinearMap.applyₗ (R := ℂ) (M₂ := Z.V) (x i)).comp
          (Multiplicity.space (F.u i) (F.K i) (T i) Z).subtype
        exact ⟨ev.comp (b.comp l),fun z ↦ by simp only [g,he,update_of_ne h]; rfl⟩
      intro x a
      unfold g
      rw [hr,update_of_ne h]
      exact hb' _ (by rw [(F.u j).member]; exact h.symm) _ _
    intro j hj x z
    obtain ⟨h,hj⟩ := not_or.mp (mt mem_insert.mpr hj)
    unfold g
    rw [hc j hj,update_of_ne (Ne.symm h)]

theorem Full.multilinear (H : F.Full T Z) (hn : Nontrivial Z.V) :
    ∃ f : MultilinearMap ℂ (fun i ↦ (T i).V) Z.V, (∃ v, f v ≠ 0) ∧
      ∀ i, F.Rule T Z f i := by
  obtain ⟨f,v,hv,hf,_⟩ := H.on_subset hn univ
  let dec : DecidableEq (Fin I.length) := inferInstance
  refine ⟨⟨f,?_,?_⟩,⟨v,hv⟩,fun i ↦ (hf i (mem_univ i)).2⟩
  · intro inst x i a b
    cases Subsingleton.elim dec inst
    obtain ⟨g,hg⟩ := (hf i (mem_univ i)).1 x
    rw [hg,hg,hg,map_add]
  intro inst x i c y
  cases Subsingleton.elim dec inst
  obtain ⟨g,hg⟩ := (hf i (mem_univ i)).1 x
  rw [hg,hg,map_smul]

end Factors
end Upq.Aq.Blocks
end
