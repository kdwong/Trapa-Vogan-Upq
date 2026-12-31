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
to allow the use of the differential of each induced action. -/
theorem External.adjacentFlags (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n)
    (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : i.val+1 = j.val) (ht : ν (σ j) ≤ ν (σ i)) :
    ∃ (T T' : Representations.{0} G.pair) (F : G.Flag T γ ν σ)
      (F' : G.Flag T' γ ν (σ * Equiv.swap i j)) (J : T.V →ₗ[ℂ] T'.V) (u : ℕ → ℂ),
      (∃ C : Picture G T γ, C.ev = F.ev ∧ C.Reciprocity) ∧
      (∃ B : Picture G T' γ, B.ev = F'.ev) ∧
      (∀ a b v, J (G.units T a b v) = G.units T' a b (J v)) ∧
      PlaneCoefficients (Space.diff γ (σ i) (σ j)) (ν (σ i)-ν (σ j)) u ∧
      ∀ (L : Space n), L.Rational → ∀ (S : L.V →ₗ[ℂ] T.V), LowerMap L (G.units T) S →
        ∀ x, (∀ v, F.ev (S v) = ⟪x,v⟫_ℂ) →
        ∀ l, L.String γ (σ i) (σ j) l x → ∀ v, F'.ev (J (S v)) = u l * F.ev (S v) := by
  obtain ⟨U,a,C,P,hP⟩ := External.compactModel G hp γ
  obtain ⟨s,r,hσ,hτ⟩ := Picture.ordered_swap ν σ i j h
  let c : Order.Crossing n := ⟨σ i,σ j,ν (σ i)-ν (σ j)⟩
  obtain ⟨J,hJ,u,hu,hev⟩ := hP.plane s r (σ i) (σ j) (ν (σ i)) (ν (σ j)) c
    (.inl ⟨rfl,rfl⟩) rfl (σ.injective.ne (by omega)) (sub_nonneg.mpr ht)
    (hσ ▸ Picture.index_perm ν σ)
  refine ⟨_,_,hP.induced ν σ,hP.induced ν (σ * Equiv.swap i j),J,u,
    ⟨P.picture _ C,rfl,hP.reciprocity _ _⟩,⟨P.picture _ C,rfl⟩,?_,hu.coefficients,?_⟩
  · intro l k v
    let Z := G.coords.generatorUnit (finSumFinEquiv l) (finSumFinEquiv k)
    change J (P.lie (Picture.ordered ν σ) Z v) =
      P.lie (Picture.ordered ν (σ * Equiv.swap i j)) Z (J v)
    rw [hσ,hτ]
    exact hJ _ _
  · intro L hl S hS x hx l hxl v
    exact hev L hl S x ⟨(P.lower _).mp hS,hxl.1,hx⟩ l hxl v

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
