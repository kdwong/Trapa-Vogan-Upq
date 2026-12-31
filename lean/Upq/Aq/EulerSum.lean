import Upq.Aq.LeviTensor

/-! # Direct sums of finite-dimensional inducing modules -/

noncomputable section
open ClassicalFPP CategoryTheory CategoryTheory.Limits Finset
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns}

theorem EulerClass.sum {D : ℕ → Representations.{0} G.pair} {d : ℕ} {A : Virtual G}
    (h : EulerClass G D d A) :
    ∃ t ≥ d, ∃ B : ℕ → Virtual G, (∀ j, Series G (D j) (B j)) ∧
      (∀ j > t, Subsingleton (D j).V) ∧
      ∀ n ≥ t, A = ∑ j ∈ range (n+1), (-1:ℤ)^(j+d) • B j := by
  obtain ⟨t,ht,B,hB,hz,rfl⟩ := h
  refine ⟨t,ht,B,hB,hz,fun n hn ↦ sum_subset (range_mono (by omega)) ?_⟩
  intro j _ hj
  rw [(hB j).trivial (hz j (by rw [mem_range] at hj; omega)),smul_zero]

theorem EulerClass.unique {D : ℕ → Representations.{0} G.pair} {d : ℕ} {A B : Virtual G}
    (h : EulerClass G D d A) (k : EulerClass G D d B) : A = B := by
  obtain ⟨m,_,X,hX,_,hx⟩ := h.sum
  obtain ⟨n,_,Y,hY,_,hy⟩ := k.sum
  rw [hx (max m n) (le_max_left _ _),hy (max m n) (le_max_right _ _),
    show X = Y from funext fun j ↦ (hX j).unique (hY j)]

namespace WeylTensor
variable (P : Parabolic G I)
variable {A g : Type} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {Q : GKCoordinates A g} [Q.Presentation]
variable (X Y : Representations.{0} P.pair)

private theorem split_sum (F : Representations.{0} P.pair ⥤ Representations.{0} Q)
    [F.Additive] :
    let i := F.map (biprod.inl : X ⟶ X ⊞ Y)
    let f := F.map (biprod.snd : X ⊞ Y ⟶ Y)
    Function.Injective (linearMap i) ∧ Function.Surjective (linearMap f) ∧
      LinearMap.range (linearMap i) = LinearMap.ker (linearMap f) := by
  let i : X ⟶ X ⊞ Y := biprod.inl
  let f : X ⊞ Y ⟶ Y := biprod.snd
  let r : X ⊞ Y ⟶ X := biprod.fst
  let s : Y ⟶ X ⊞ Y := biprod.inr
  have h₃ : i ≫ f = 0 := biprod.inl_snd
  have h₄ : r ≫ i + f ≫ s = 𝟙 (X ⊞ Y) := biprod.total
  have h := congrArg (fun a ↦ linearMap (F.map a)) h₄
  rw [F.map_add,F.map_comp,F.map_comp,linearMap_add,linearMap_comp,linearMap_comp,
    F.map_id,linearMap_id] at h
  refine ⟨injective_of_mono (F.map i),surjective_of_epi (F.map f),le_antisymm ?_ ?_⟩
  · rw [LinearMap.range_le_ker_iff,← linearMap_comp,← F.map_comp,h₃,F.map_zero,linearMap_zero]
  intro x hx
  have hx' : linearMap (F.map f) x = 0 := hx
  refine ⟨linearMap (F.map r) x,?_⟩
  simpa only [LinearMap.add_apply,LinearMap.comp_apply,hx',
    map_zero,add_zero,LinearMap.id_apply] using LinearMap.congr_fun h x

theorem finite_sum (hX : FiniteDimensional ℂ X.V) (hY : FiniteDimensional ℂ Y.V) :
    FiniteDimensional ℂ (X ⊞ Y).V := by
  obtain ⟨_,hf,he⟩ := split_sum P X Y (𝟭 _)
  exact Module.Finite.of_exact (f := linearMap (biprod.inl : X ⟶ X ⊞ Y))
    (g := linearMap (biprod.snd : X ⊞ Y ⟶ Y)) (LinearMap.exact_iff.mpr he.symm) hf

theorem inducing_sum {α : Type} (e : α ≃ Fin (p+q))
    (hX : FiniteDimensional ℂ X.V) (hY : FiniteDimensional ℂ Y.V) :
    inducing P e (X ⊞ Y) = inducing P e X + inducing P e Y := by
  let F := P.N.normalizedInflationFunctor
  have : FiniteDimensional ℂ (F.obj X).V := hX
  have : FiniteDimensional ℂ (F.obj Y).V := hY
  have h := finite_sum P X Y hX hY
  have : FiniteDimensional ℂ (F.obj (X ⊞ Y)).V := h
  obtain ⟨hi,hf,he⟩ := split_sum P X Y F
  have hw : Weights P e (F.obj (X ⊞ Y)) (inducing P e X + inducing P e Y) :=
    IsCharacter.add (B := fun a ↦ (F.obj (X ⊞ Y)).action (coordinate P e a))
      (inducing_weights P e X hX) (inducing_weights P e Y hY)
      (linearMap (F.map biprod.inl)) (linearMap (F.map biprod.snd)) hi hf he
      (fun a v ↦ (morphism_intertwines _).1 _ _) (fun a v ↦ (morphism_intertwines _).1 _ _)
  exact moment_ext fun l ↦ (inducing_weights P e _ h l).trans (hw l).symm

abbrev HasEuler (U : Representations.{0} P.pair) (v : Virtual G) :=
  EulerClass G (fun j ↦ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj U)
    P.N.degree v

theorem euler_sum {v w : Virtual G} (hv : HasEuler P X v) (hw : HasEuler P Y w) :
    HasEuler P (X ⊞ Y) (v+w) := by
  let R (j : ℕ) := P.N.normalizedCoinductionFunctor ⋙ derived P j
  have hs (j : ℕ) :
      ExactPair (G := G) ((R j).map (biprod.inl : X ⟶ X ⊞ Y)) ((R j).map biprod.snd) := by
    have : (derived P j).Additive := by
      unfold derived zuckermanDerived
      exact SectionTen.derived_additive _ _
    exact ⟨(split_sum P X Y (R j)).1,(split_sum P X Y (R j)).2.1,(split_sum P X Y (R j)).2.2⟩
  obtain ⟨m,hm,B,hB,hb,he⟩ := EulerClass.sum hv
  obtain ⟨n,hn,C,hC,hc,hf⟩ := EulerClass.sum hw
  refine ⟨max m n,hm.trans (le_max_left _ _),fun j ↦ B j + C j,
    fun j ↦ (hs j).add (hB j) (hC j),?_,?_⟩
  · intro j hj
    have hz := hb j (by omega)
    have hy := hc j (by omega)
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a,ha⟩ := (hs j).lift (x := x) (hy.elim _ _)
    obtain ⟨b,hb⟩ := (hs j).lift (x := y) (hy.elim _ _)
    rw [← ha,← hb,hz.elim a b]
  rw [he (max m n) (le_max_left _ _),hf (max m n) (le_max_right _ _),← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ (smul_add _ _ _).symm

end WeylTensor
end Upq.Aq.Pf
end
