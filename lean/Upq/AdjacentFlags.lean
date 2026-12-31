import Upq.FlagIntertwiners
import Upq.MultiplicityPolynomial

/-! # A single rank-one integral between two flag modules -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T T' : Representations.{0} G.pair}
    {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}

namespace Picture
open Angular.Order

theorem index_perm (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (indices (ordered ν σ)).Perm (List.finRange n) := by
  have he : indices (ordered ν σ) = (List.finRange n).map σ := by
    rw [indices,ordered,List.map_map]
    rfl
  rw [he]
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
    (List.nodup_finRange n)).mpr
  intro i
  exact ⟨fun _ ↦ List.mem_finRange i,fun _ ↦ List.mem_map.mpr
    ⟨σ.symm i,List.mem_finRange _,Equiv.apply_symm_apply _ _⟩⟩

/-- Interchanging consecutive entries of the inducing order changes
exactly two adjacent labelled exponents in the compact picture. -/
theorem ordered_swap (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : i.val+1 = j.val) :
    ∃ s r : Signed n,
      ordered ν σ = s ++ (σ i,ν (σ i))::(σ j,ν (σ j))::r ∧
      ordered ν (σ * Equiv.swap i j) = s ++ (σ j,ν (σ j))::(σ i,ν (σ i))::r := by
  let a := (List.finRange n).take i.val
  let b := (List.finRange n).drop (j.val+1)
  have hd : List.finRange n = a ++ i :: j :: b := by
    have h₁ : i.val < (List.finRange n).length := by simp
    have h₂ : j.val < (List.finRange n).length := by simp
    have he := (List.take_append_drop i.val (List.finRange n)).symm
    rw [List.drop_eq_getElem_cons h₁,h,List.drop_eq_getElem_cons h₂] at he
    rw [show (List.finRange n)[i.val]'h₁ = i by apply Fin.ext; simp,
      show (List.finRange n)[j.val]'h₂ = j by apply Fin.ext; simp] at he
    exact he
  have hn := List.nodup_finRange n
  rw [hd,List.nodup_append] at hn
  obtain ⟨_,hn,hdis⟩ := hn
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  let f (k : Fin n) := (σ k,ν (σ k))
  let g (k : Fin n) := (σ (Equiv.swap i j k),ν (σ (Equiv.swap i j k)))
  have ha : a.map g = a.map f := by
    apply List.map_congr_left
    intro k hk
    have hi : k ≠ i := hdis k hk i (by simp)
    have hj : k ≠ j := hdis k hk j (by simp)
    simp [f,g,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hb : b.map g = b.map f := by
    apply List.map_congr_left
    intro k hk
    have hi : k ≠ i := fun e ↦ hn.1.2 (e ▸ hk)
    have hj : k ≠ j := fun e ↦ hn.2.1 (e ▸ hk)
    simp [f,g,Equiv.swap_apply_of_ne_of_ne hi hj]
  refine ⟨a.map f,b.map f,?_,?_⟩
  · change (List.finRange n).map f = _
    rw [hd,List.map_append,List.map_cons,List.map_cons]
  · change (List.finRange n).map g = _
    rw [hd,List.map_append,List.map_cons,List.map_cons,ha,hb]
    simp [g]

end Picture

/-- Induction in stages and the unnormalized SL(2,ℂ) integral of Garrett,
§2. The source and target of the rank-one integral are kept separately
to allow the use of the differential of each induced action. See
entry 10 of the catalogue of assumptions for the homogeneous beta relations. -/
theorem External.adjacentFlags (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n)
    (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : i.val+1 = j.val) (ht : ν (σ j) ≤ ν (σ i)) :
    ∃ (T T' : Representations.{0} G.pair) (F : G.Flag T γ ν σ)
      (F' : G.Flag T' γ ν (σ * Equiv.swap i j)) (J : T.V →ₗ[ℂ] T'.V) (u : ℕ → ℂ),
      (∀ a b v, J (G.units T a b v) = G.units T' a b (J v)) ∧
      PlaneCoefficients (Space.diff γ (σ i) (σ j)) (ν (σ i)-ν (σ j)) u ∧
      ∀ (L : Space n), L.Rational → ∀ (S : L.V →ₗ[ℂ] T.V), LowerMap L (G.units T) S →
        ∀ x, (∀ v, F.ev (S v) = ⟪x,v⟫_ℂ) →
        ∀ l, L.String γ (σ i) (σ j) l x → ∀ v, F'.ev (J (S v)) = u l * F.ev (S v) := by
  let A : Order n := ⟨fun _ ↦ ⟨0,0,le_rfl⟩,σ⟩
  obtain ⟨U,⟨F₀⟩⟩ := External.flag G hp γ A.ν A.σ
  obtain ⟨C,_,_,π,hπ⟩ := External.compactModel (A := A) F₀
  obtain ⟨T,F,e,he,hk,h₁⟩ := hπ.realizes ν σ
  obtain ⟨T',F',e',he',_,h₂⟩ := hπ.realizes ν (σ * Equiv.swap i j)
  obtain ⟨s,r,hσ,hτ⟩ := Picture.ordered_swap ν σ i j h
  have hperm : (Order.indices A.start).Perm
      (Order.indices (s ++ (σ i,ν (σ i))::(σ j,ν (σ j))::r)) := by
    rw [← hσ]
    exact (Picture.index_perm A.ν A.σ).trans (Picture.index_perm ν σ).symm
  let c : Order.Crossing n := ⟨σ i,σ j,ν (σ i)-ν (σ j)⟩
  obtain ⟨J,hJ,u,hu,hev⟩ := hπ.family.plane s r (σ i) (σ j) (ν (σ i)) (ν (σ j)) c
    (.inl ⟨rfl,rfl⟩) rfl (σ.injective.ne (by omega)) (sub_nonneg.mpr ht) hperm
  let K := e'.symm.toLinearMap.comp (J.comp e.toLinearMap)
  have hK (v) : e' (K v) = J (e v) := e'.apply_symm_apply _
  refine ⟨T,T',F,F',K,u,?_,hu,?_⟩
  · intro a b v
    apply e'.injective
    rw [hK,UnitaryPair.units,UnitaryPair.units,h₁,h₂,hK,hσ,hτ]
    exact hJ.lie _ _
  · intro L hl S hS x hx l hxl v
    have hr : C.Represents (L := L) (e.toLinearMap.comp S) x := by
      refine ⟨?_,hxl.1,fun y ↦ (he _).trans (hx y)⟩
      intro ij z
      exact (congrArg e (hS ij z)).trans (hk ij (S z))
    rw [← he',hK,← he]
    exact hev L hl _ _ hr l hxl v

namespace Picture
variable {C : Picture G T γ} {B : Picture G T' γ} {i j : Fin n} {t : ℝ}

/-- The equation on Lie algebra actions and the coefficient on each
compact string after normalization by the initial coefficient. -/
structure PlaneMap (C : Picture G T γ) (B : Picture G T' γ)
    (i j : Fin n) (t : ℝ) (J : T.V →ₗ[ℂ] T'.V) : Prop where
  units : ∀ a b v, J (G.units T a b v) = G.units T' a b (J v)
  scalar : ∀ (L : Space n), L.Rational → ∀ S x, C.Represents (L := L) S x →
    ∀ l, L.String γ i j l x → ∀ v,
      B.ev (J (S v)) = (Angular.scalar (Space.diff γ i j) l t : ℂ) * C.ev (S v)

end Picture
end Upq