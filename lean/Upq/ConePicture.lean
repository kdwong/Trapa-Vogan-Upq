import Upq.OrderedLast
import Upq.ConeAdjoint
import Upq.ConeCharacter
import Upq.ConeFixed
import Upq.ConeGrading

/-! # Last-axis reflection in the common compact realization -/

noncomputable section
open ClassicalFPP Module
open scoped ComplexConjugate
namespace Upq.Picture
open Angular Angular.Order Angular.Cone
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Weight n} {C : Picture G T γ} {P : InductionSpace G T} {a : Axes p n}

theorem Realizes.reflection (hr : C.Realizes a P) (h : C.Averaged)
    (ho : ∀ ν σ Z x y, C.metric (P.lie (ordered ν σ) Z x) y =
      C.metric x (-(P.lie (ordered (-ν) σ) (G.context.conjugation.lie Z) y)))
    (s : Signed n) (i : Fin n) (t : ℝ) (ht : 0 ≤ t)
    (hp : (indices (s ++ [(i,t)])).Perm (List.finRange n)) :
    ∃ J : Module.End ℂ T.V, (∀ Z x, J (P.lie (s ++ [(i,t)]) Z x) =
      P.lie (s ++ [(i,-t)]) Z (J x)) ∧ ConeAction G T J (γ i) t := by
  obtain ⟨ν,μ,σ,hi,hν,hm,he,hs,hr'⟩ := ordered_last hp
  obtain ⟨F,ha,hf⟩ := hr ν σ
  obtain ⟨H,hb,hh⟩ := hr μ σ
  have hn : n ≤ p := by
    have hc := Fintype.card_congr a
    simp only [Fintype.card_sum,Fintype.card_fin] at hc
    omega
  obtain ⟨u,hu⟩ := cone_solution (p-n) (γ i) ht
  let B : Cone.Metric (P.member (ordered ν σ)).V := ⟨C.metric,h.symm,C.positive⟩
  have hc := compact_block (P.member (ordered ν σ)) F.a i B (upper_adjoint ho _)
  obtain ⟨φ,hφ⟩ := Cone.reflection F H (ha.trans hb.symm) hn hi hm he hc
    (show Solution (p-n) (γ i) (ν i) u from hν.symm ▸ hu)
  let J := Representations.linearMap φ
  rw [← hs,← hr']
  have hj : ∀ Z x, J (P.lie (ordered ν σ) Z x) = P.lie (ordered μ σ) Z (J x) :=
    (Representations.morphism_intertwines φ).1
  refine ⟨J,hj,u,hu.harmonics,scalar_on_fixed H (P.carries _ _ hj).units ?_⟩
  intro x hx
  have hz (k l : Fin (p-n+1)) : block (P.member (ordered ν σ)) F.a i k l x = 0 := by
    rw [block,P.diagonal _ _ _ ((axis_sign F.a i k).trans (axis_sign F.a i l).symm)]
    cases k using Fin.cases <;> cases l using Fin.cases <;> exact hx _ _
  have e := hφ x hz
  rw [hh,hf] at e
  rw [hh]
  exact e

end Upq.Picture
end
