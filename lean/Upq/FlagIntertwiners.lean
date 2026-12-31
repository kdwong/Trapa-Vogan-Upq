import Upq.InductionSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The compact picture and the elementary rank-one integrals -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n} {A : Order n}

namespace Angular
open Finset Filter Topology

/-- The radial terms in Garrett, §2, after angular integration.
The factor π, common to every compact type, is left in the
normalizing scalar. -/
def radialIntegral (d l : ℕ) (x : ℝ) : ℝ :=
  (∑ a ∈ range (l+1), (-1 : ℝ)^a * l.choose a * (d+l).choose a *
    a.factorial * Real.Gamma (x+d/2+((l-a : ℕ) : ℝ))) /
      Real.Gamma (x+d/2+1+l)

private theorem gamma_shift {z : ℝ} (hz : 0 < z) (l : ℕ) :
    Real.Gamma (z+l) = Real.Gamma z * rising z l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one (by positivity : z+l ≠ 0),ih]
    unfold rising
    rw [prod_range_succ]
    ring

theorem radialIntegral_clear (d l : ℕ) {x : ℝ} (hx : 0 < x) :
    radialIntegral d l x * rising (x+d/2+1) l =
      radialIntegral d 0 x * betaSum d l x := by
  have hz : 0 < x+d/2 := by positivity
  have hz' : 0 < x+d/2+1 := by positivity
  have he (k : ℕ) : radialIntegral d k x =
      Real.Gamma (x+d/2) * betaSum d k x /
      (Real.Gamma (x+d/2+1) * rising (x+d/2+1) k) := by
    rw [radialIntegral,gamma_shift hz',betaSum,mul_sum]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [gamma_shift hz]
    ring
  rw [he,he 0,betaSum_eq d 0,rising_zero,rising_zero]
  have h₁ := (Real.Gamma_pos_of_pos hz').ne'
  have h₂ := (rising_pos hz' l).ne'
  generalize rising (x+d/2+1) l = b at h₂ ⊢
  field_simp

/-- A nonzero coefficient of the intertwining family at the specified
parameter. A common scalar is allowed to depend on the regular parameter,
including when a pole has to be removed. -/
structure PlaneLimit (d : ℕ) (t : ℝ) (u : ℕ → ℂ) : Prop where
  nonzero : ∃ l, u l ≠ 0
  regular : ∃ (z : ℕ → ℝ) (c : ℕ → ℂ), (∀ k, 0 < z k) ∧ Tendsto z atTop (𝓝 t) ∧
    ∀ l, Tendsto (fun k ↦ c k * (radialIntegral d l (z k) : ℂ)) atTop (𝓝 (u l))

theorem PlaneLimit.coefficients {d t u} (h : PlaneLimit d t u) :
    PlaneCoefficients d t u := by
  refine ⟨h.nonzero,?_⟩
  intro l
  obtain ⟨z,c,hp,hz,hc⟩ := h.regular
  have h₁ : Continuous (fun x : ℝ ↦ (rising (x+d/2+1) l : ℂ)) := by
    unfold rising
    fun_prop
  have h₂ : Continuous (fun x : ℝ ↦ (betaSum d l x : ℂ)) := by
    simp only [betaSum_product]
    fun_prop
  apply tendsto_nhds_unique ((hc l).mul ((h₁.tendsto t).comp hz))
  apply ((hc 0).mul ((h₂.tendsto t).comp hz)).congr'
  filter_upwards with k
  simp only [Function.comp_apply,mul_assoc,← Complex.ofReal_mul,radialIntegral_clear d l (hp k)]

end Angular

namespace Picture
open Angular.Order ClassicalFPP.RationalComodule

variable (C : Picture G T γ)

def IntegralAction (J : Module.End ℂ T.V) (c : Crossing n) : Prop :=
  ∃ u : ℕ → ℂ, PlaneLimit (Space.diff γ c.i c.j) c.x u ∧
    ∀ (L : Space n), L.Rational → ∀ S x, C.Represents S x →
      ∀ l, L.String γ c.i c.j l x → ∀ v, C.ev (J (S v)) = u l * C.ev (S v)

/-- Real parabolic induction at all real parameters on the common
compact space. Evaluation at the identity and the inner product are fixed. -/
structure CompactModel (a : Axes p n) (P : InductionSpace G T) : Prop where
  compact : a.CompactInduction (G.units T) γ C.ev
  averaged : C.Averaged
  hc : ∀ ν σ, (P.member (ordered ν σ)).IsHarishChandra
  differential : ∀ ν σ, a.Differential (G.units (P.member (ordered ν σ))) γ ν σ C.ev
  opposite : ∀ ν σ Z x y, C.metric (P.lie (ordered ν σ) Z x) y =
    C.metric x (-(P.lie (ordered (-ν) σ) (G.context.conjugation.lie Z) y))
  metric : ∀ k x y, C.metric (atPoint (G.context.conjugation.coordinate.point k).ofConv
    T.coaction x) (atPoint k.ofConv T.coaction y) = C.metric x y
  cone : ∀ (s : Signed n) (i : Fin n) (t : ℝ), 0 ≤ t →
    (indices (s ++ [(i,t)])).Perm (List.finRange n) →
    ∃ J : Module.End ℂ T.V, (∀ Z x, J (P.lie (s ++ [(i,t)]) Z x) =
      P.lie (s ++ [(i,-t)]) Z (J x)) ∧ ConeAction G T J (γ i) t
  plane : ∀ (s r : Signed n) (i j : Fin n) (x y : ℝ) (c : Crossing n),
    (c.i = i ∧ c.j = j ∨ c.i = j ∧ c.j = i) → c.x = x-y → c.i ≠ c.j → 0 ≤ c.x →
    (indices (s ++ (i,x)::(j,y)::r)).Perm (List.finRange n) →
    ∃ J : Module.End ℂ T.V, (∀ Z v, J (P.lie (s ++ (i,x)::(j,y)::r) Z v) =
      P.lie (s ++ (j,y)::(i,x)::r) Z (J v)) ∧ C.IntegralAction J c

namespace CompactModel
variable {C} {a : Axes p n} {P : InductionSpace G T} (h : C.CompactModel a P)

def induced (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    G.Flag (P.member (ordered ν σ)) γ ν σ :=
  ⟨a,C.ev,h.hc ν σ,P.compact _ h.compact,h.differential ν σ⟩

include h in
theorem reciprocity (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (P.picture (ordered ν σ) C).Reciprocity :=
  Picture.reciprocity (h.hc ν σ) (P.compact _ h.compact) (P.averaged _ h.averaged)

include h in
theorem family (A : Order n) : (P.picture A.start C).Family A P.actions := by
  have perm : (indices A.start).Perm (List.finRange n) := index_perm A.ν A.σ
  have carries (s t : Signed n) {J : Module.End ℂ T.V}
      (hJ : ∀ Z x, J (P.lie s Z x) = P.lie t Z (J x)) :
      Carries G (P.member A.start) P.actions s t J := by
    have hj := P.carries s t hJ
    refine ⟨hJ,fun k x ↦ ?_,?_⟩
    · rw [P.coaction]
      exact hj.compact k x
    · rintro ⟨⟨i,j⟩,he⟩ v
      change J (G.units (P.member A.start) i j v) = G.units (P.member A.start) i j (J v)
      rw [P.diagonal A.start i j he]
      exact hj.units ⟨(i,j),he⟩ v
  refine ⟨fun _ ↦ rfl,h.opposite A.ν A.σ,?_,?_,?_⟩
  · intro k x y
    rw [P.coaction]
    exact h.metric k x y
  · intro s i t ht hs
    obtain ⟨J,hJ,u,hu,hv⟩ := h.cone s i t ht (hs.symm.trans perm)
    refine ⟨J,carries _ _ hJ,u,hu,fun v hf ↦ hv v fun i j ↦ ?_⟩
    rw [← P.diagonal A.start (.inl i) (.inl j) rfl]
    exact hf i j
  · intro s r i j x y c hl hx hn hp hσ
    obtain ⟨J,hJ,u,hu,he⟩ := h.plane s r i j x y c hl hx hn hp (hσ.symm.trans perm)
    refine ⟨J,carries _ _ hJ,u,hu.coefficients,fun L hL S v hs ↦
      he L hL S v ⟨(P.lower _).mp hs.1,hs.2⟩⟩

end CompactModel
end Picture

/-- Normalized induction in the compact picture with the invariant
integral and the rank-one intertwiners of Knapp and Stein. -/
axiom External.compactModel (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n) :
    ∃ (T : Representations.{0} G.pair) (a : Axes p n) (C : Picture G T γ)
      (P : Picture.InductionSpace G T), C.CompactModel a P

theorem External.flag (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n) (ν : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ∃ T : Representations.{0} G.pair, Nonempty (G.Flag T γ ν σ) := by
  obtain ⟨_,_,_,_,h⟩ := External.compactModel G hp γ
  exact ⟨_,⟨h.induced ν σ⟩⟩

def UnitaryPair.Flag.HasPicture (F : G.Flag T γ A.ν A.σ) : Prop :=
  ∃ C : Picture G T γ, C.ev = F.ev ∧ C.Reciprocity ∧
    ∃ π : Picture.Actions G T, C.Family A π

theorem External.flagIntertwiners (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n)
    (A : Order n) : ∃ (T : Representations.{0} G.pair) (F : G.Flag T γ A.ν A.σ),
      F.HasPicture (A := A) := by
  obtain ⟨T,a,C,P,h⟩ := External.compactModel G hp γ
  exact ⟨_,h.induced A.ν A.σ,P.picture A.start C,rfl,h.reciprocity _ _,_,h.family A⟩

theorem Picture.occurs {C : Picture G T γ} (hc : C.Reciprocity) (ht : T.IsHarishChandra)
    (h : Antitone γ) : G.Occurs T (dominantLower p h) := by
  rw [G.occurs_iff_positive T ht,G.mult_eq T ht,Picture.line hc ht h]
  exact Nat.one_pos

end Upq
