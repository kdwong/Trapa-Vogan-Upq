import Upq.CompactReciprocity
import Upq.OppositionForm
import Upq.PrincipalQuotient
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Upq.ParabolicParameters

/-! # External inputs for individual rank-one groups

See entry 10 of the catalogue of assumptions for the conventions. The assertion
below gives a compact picture, its probability integral and Lie actions
for the various inducing orders. Its maps are elementary unnormalized
rank-one intertwiners. No product is specified. -/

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

/-- The compact picture with fixed labels realizes every change of
inducing order and real exponents. Restriction to the maximal compact
group identifies the compact action and evaluation at the identity. -/
def ordered (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Signed n :=
  (List.finRange n).map (fun k ↦ (σ k,ν (σ k)))

variable (C : Picture G T γ)

def Realizes (π : Actions G T) : Prop :=
  ∀ (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    ∃ (U : Representations.{0} G.pair) (F : G.Flag U γ ν σ) (e : U.V ≃ₗ[ℂ] T.V),
      (∀ v, C.ev (e v) = F.ev v) ∧
      Compact.Intertwines (G.units U) (G.units T) e.toLinearMap ∧
      ∀ Z v, e (U.action Z v) = π (ordered ν σ) Z (e v)

def IntegralAction (J : Module.End ℂ T.V) (c : Crossing n) : Prop :=
  ∃ u : ℕ → ℂ, PlaneLimit (Space.diff γ c.i c.j) c.x u ∧
    ∀ (L : Space n), L.Rational → ∀ S x, C.Represents S x →
      ∀ l, L.String γ c.i c.j l x → ∀ v, C.ev (J (S v)) = u l * C.ev (S v)

/-- The compact integral for opposite parameters and the elementary
rank-one intertwiners, with no condition on their total product. -/
structure CompactModel (A : Order n) (π : Actions G T) : Prop where
  realizes : C.Realizes π
  start : ∀ Z, π A.start Z = T.action Z
  opposite : ∀ Z x y, C.metric (T.action Z x) y =
    C.metric x (-(π A.finish (G.context.conjugation.lie Z) y))
  metric : ∀ k x y, C.metric (atPoint (G.context.conjugation.coordinate.point k).ofConv
    T.coaction x) (atPoint k.ofConv T.coaction y) = C.metric x y
  cone : ∀ (s : Signed n) (i : Fin n) (t : ℝ), 0 ≤ t →
    (indices A.start).Perm (indices (s ++ [(i,t)])) →
    ∃ J, Carries G T π (s ++ [(i,t)]) (s ++ [(i,-t)]) J ∧ ConeAction G T J (γ i) t
  plane : ∀ (s r : Signed n) (i j : Fin n) (x y : ℝ) (c : Crossing n),
    (c.i = i ∧ c.j = j ∨ c.i = j ∧ c.j = i) → c.x = x-y → c.i ≠ c.j → 0 ≤ c.x →
    (indices A.start).Perm (indices (s ++ (i,x)::(j,y)::r)) →
    ∃ J, Carries G T π (s ++ (i,x)::(j,y)::r) (s ++ (j,y)::(i,x)::r) J ∧ C.IntegralAction J c


theorem CompactModel.family {C : Picture G T γ} {π : Actions G T}
    (h : C.CompactModel A π) : C.Family A π := by
  refine ⟨h.start,h.opposite,h.metric,h.cone,?_⟩
  intro s r i j x y c hl hx hn hp hσ
  obtain ⟨J,hJ,u,hu,he⟩ := h.plane s r i j x y c hl hx hn hp hσ
  exact ⟨J,hJ,u,hu.coefficients,he⟩

end Picture

/-- Compact integral for normalized induction and induction in stages,
Knapp–Stein meromorphic rank-one intertwiners, the plane beta integral
of Garrett §2 and the elementary null-cone transitions of Howe–Tan §4.
A nonzero leading Laurent coefficient is used at each specialization. -/
axiom External.compactModel (F : G.Flag T γ A.ν A.σ) :
    ∃ C : Picture G T γ, C.ev = F.ev ∧ C.Averaged ∧
      ∃ π : Picture.Actions G T, C.CompactModel A π

theorem External.flagIntertwiners (F : G.Flag T γ A.ν A.σ) :
    ∃ C : Picture G T γ, C.ev = F.ev ∧ C.Averaged ∧
      ∃ π : Picture.Actions G T, C.Family A π := by
  obtain ⟨C,he,ha,π,hπ⟩ := External.compactModel (A := A) F
  exact ⟨C,he,ha,π,hπ.family⟩

theorem UnitaryPair.Flag.picture (F : G.Flag T γ A.ν A.σ) :
    ∃ C : Picture G T γ, C.ev = F.ev ∧ C.Reciprocity ∧
      ∃ π : Picture.Actions G T, C.Family A π := by
  obtain ⟨C,he,ha,π,hf⟩ := External.flagIntertwiners (A := A) F
  exact ⟨C,he,Picture.reciprocity F.hc (a := F.a) (by rw [he]; exact F.compact) ha,π,hf⟩

theorem Picture.occurs {C : Picture G T γ} (hc : C.Reciprocity) (ht : T.IsHarishChandra)
    (h : Antitone γ) : G.Occurs T (dominantLower p h) := by
  rw [G.occurs_iff_positive T ht,G.mult_eq T ht,Picture.line hc ht h]
  exact Nat.one_pos

end Upq