import Upq.Aq.LeviCoefficient
import Upq.Aq.InductionExact

/-! # Extracting simple Levi constituents from diagonal characters -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  {X Y Z : Representations.{0} P.pair}

theorem normalized_character_basis (h : FiniteDimensional ℂ X.V)
    {s : Type} [Fintype s] (b : Module.Basis s ℂ X.V) (w : s → Fin (p+q) → ℤ)
    (hw : ∀ i j, P.normalized X (P.diagonal i) (b j) = (w j i:ℂ) • b j) :
    inducing P (Equiv.refl _) X = ∑ j, AddMonoidAlgebra.single (w j) 1 := by
  have H := inducing_weights P (Equiv.refl _) X h
  unfold Weights at H
  simp only [coordinate_unit] at H
  have ht := character_of_eigenbasis (A := fun i ↦ P.normalized X (P.diagonal i)) b w hw
  exact moment_ext fun l ↦ (H l).trans (ht l).symm

theorem inducing_exact (i : Y ⟶ X) (f : X ⟶ Z)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
    (hx : FiniteDimensional ℂ X.V) (hy : FiniteDimensional ℂ Y.V) (hz : FiniteDimensional ℂ Z.V) :
    inducing P (Equiv.refl _) X = inducing P (Equiv.refl _) Y + inducing P (Equiv.refl _) Z := by
  let F := P.N.normalizedInflationFunctor
  have : FiniteDimensional ℂ (F.obj X).V := hx
  have : FiniteDimensional ℂ (F.obj Y).V := hy
  have : FiniteDimensional ℂ (F.obj Z).V := hz
  let e := Equiv.refl (Fin (p+q))
  have hw : Weights P e (F.obj X) (inducing P (Equiv.refl _) Y + inducing P (Equiv.refl _) Z) :=
    IsCharacter.add (B := fun a ↦ (F.obj X).action (coordinate P e a))
      (inducing_weights P e Y hy) (inducing_weights P e Z hz)
      (linearMap (F.map i)) (linearMap (F.map f)) hi hf he
      (fun a v ↦ (morphism_intertwines _).1 _ _) (fun a v ↦ (morphism_intertwines _).1 _ _)
  exact moment_ext fun l ↦ (inducing_weights P e _ hx l).trans (hw l).symm

theorem inducing_trivial (hx : FiniteDimensional ℂ X.V) (h : Subsingleton X.V) : inducing P (Equiv.refl _) X = 0 := by
  obtain ⟨s,b,w,hw⟩ := normalized_basis P X
  have : Finite s := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  have : IsEmpty s := ⟨fun i ↦ b.ne_zero i (h.elim _ _)⟩
  rw [normalized_character_basis P hx b w hw,Finset.sum_of_isEmpty]

theorem euler_iso (f : X ≅ Y) {A B} (ha : HasEuler P X A) (hb : HasEuler P Y B) : A = B := by
  apply EulerClass.unique ha
  obtain ⟨n,hn,W,hW,hw,he⟩ := hb
  let e (j : ℕ) := (P.N.rightInductionFunctor G.algebraic.preservesBracket j).mapIso f
  refine ⟨n,hn,W,fun j ↦ (hW j).of_iso (e j),?_,he⟩
  intro j hj
  have := hw j hj
  exact (injective_of_mono (e j).hom).subsingleton

inductive Factor (P : Parabolic G I) : RingOf (Fin (p+q)) → Virtual G → Prop
  | simple (X : Representations.{0} P.pair) (hx : FiniteDimensional ℂ X.V)
      (hn : Nontrivial X.V) (hs : NoProper P (P.normalized X))
      {A} (ha : HasEuler P X A) : Factor P (inducing P (Equiv.refl _) X) A

variable {P} {D F : RingOf (Fin (p+q))} {A B : Virtual G}

theorem Factor.weights (h : Factor P F A) :
    (∀ x, 0 ≤ F.coeff x) ∧ (∃ x, 0 < F.coeff x) := by
  cases h with
  | @simple X hx hn hs _ ha =>
    obtain ⟨s,b,w,hw⟩ := normalized_basis P X
    have : Finite s := Module.Finite.finite_basis b
    let := Fintype.ofFinite s
    obtain ⟨i⟩ := b.index_nonempty
    rw [normalized_character_basis P hx b w hw,AddMonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    exact ⟨fun _ ↦ sum_nonneg fun _ _ ↦ by split <;> norm_num, w i,
      sum_pos' (fun _ _ ↦ by split <;> norm_num) ⟨i,mem_univ i,by simp⟩⟩

theorem extreme_of_maximal (X : Representations.{0} P.pair) (hx : FiniteDimensional ℂ X.V)
    {x : Fin (p+q) → ℤ} (h : 0 < (inducing P (Equiv.refl _) X).coeff x)
    (hmax : ∀ y, 0 < (inducing P (Equiv.refl _) X).coeff y → score y ≤ score x) :
    Nonempty (Extreme P X x) := by
  obtain ⟨s,b,w,hw⟩ := normalized_basis P X
  have : Finite s := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  rw [normalized_character_basis P hx b w hw,AddMonoidAlgebra.coeff_sum] at h hmax
  simp only [Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at h hmax
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  obtain rfl : w k = x := by by_contra hn; exact hk (if_neg hn)
  have htop (j) := hmax (w j) (sum_pos' (fun _ _ ↦ by split <;> norm_num)
    ⟨j,mem_univ j,by simp⟩)
  refine ⟨⟨b k,b.coord k,by simp,extreme_annihilates b w hw k htop,
    extreme_vector b w hw k htop,?_⟩⟩
  intro i v
  have he : P.matrixUnit i i = P.diagonal i := by rw [Parabolic.matrixUnit,dif_pos rfl]; rfl
  rw [he]
  exact coordinate_dual b _ _ (hw i) k v

theorem Factor.equal_of_maximal (h : Factor P F A) (g : Factor P D B)
    {x : Fin (p+q) → ℤ} (hx : 0 < F.coeff x) (hy : 0 < D.coeff x)
    (hm : ∀ y, 0 < F.coeff y → score y ≤ score x)
    (hn : ∀ y, 0 < D.coeff y → score y ≤ score x) : F = D ∧ A = B := by
  cases h with
  | @simple X hf hu hs _ ha =>
    cases g with
    | @simple Y hg hv ht _ hb =>
      obtain ⟨u⟩ := extreme_of_maximal X hf hx hm
      obtain ⟨v⟩ := extreme_of_maximal Y hg hy hn
      obtain ⟨e⟩ := u.iso v hs ht
      refine ⟨?_,euler_iso P e ha hb⟩
      obtain ⟨s,b,w,hw⟩ := normalized_basis P X
      have : Finite s := Module.Finite.finite_basis b
      let := Fintype.ofFinite s
      let E := LinearEquiv.ofBijective (linearMap e.hom)
        ⟨injective_of_mono _,surjective_of_epi _⟩
      rw [normalized_character_basis P hf b w hw]
      symm
      apply normalized_character_basis P hg (b.map E)
      intro i j
      rw [Module.Basis.map_apply,← map_smul,← hw]
      exact ((morphism_intertwines (P.N.normalizedInflationFunctor.map e.hom)).1
        (P.into (P.diagonal i)) (b j)).symm

end Upq.Aq.Pf.WeylTensor
end
