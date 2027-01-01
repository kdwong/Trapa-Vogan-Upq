import Upq.Aq.InducedQuotient
import Upq.Aq.RealSeries

/-! # Detection of inducing types by regular coefficients -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a b : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

open private Upq.Aq.Pf.WeylTensor.chamber_unique from Upq.Aq.LeviNumerator in
theorem regular_coefficient {α κ : Type} [Fintype α] [DecidableEq α]
    {c : α → κ} {r y z : α → ℤ} (hr : chamber c r r)
    (hy : ∀ i j, c i = c j → r i < r j → y i ≤ y j)
    (hz : chamber c r z) :
    (numerator c y).coeff z = if y = z then 1 else 0 := by
  rw [numerator,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,sum_eq_single 1]
  · simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  · intro τ _ ht
    split
    · next hc =>
      rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
      refine if_neg fun h ↦ ht ?_
      subst z
      have hi : Function.Injective (fun i ↦ (c i,y i)) := by
        intro i j he
        apply τ.symm.injective
        apply hz.1
        change (c (τ.symm i),y (τ (τ.symm i))) = (c (τ.symm j),y (τ (τ.symm j)))
        rwa [← hc (τ.symm i),← hc (τ.symm j),τ.apply_symm_apply,τ.apply_symm_apply]
      have hch : chamber c r y := ⟨hi,fun i j e h ↦
        lt_of_le_of_ne (hy i j e h) fun eq ↦ h.ne (congrArg r (hi (Prod.ext e eq)))⟩
      exact Upq.Aq.Pf.WeylTensor.chamber_unique c hr hch τ hc hz
    · rfl
  · simp

/-- Existence of the principal series with a finite composition series. -/
def Realized (G : UnitaryPair p q) (a : Axial p q h) (σ : Perm (Fin q))
    (x : AllSlots q h → ℤ) : Prop :=
  ∃ (M : Representations.{0} G.pair) (A : Virtual G),
    Series G M A ∧ Nonempty (Induced a σ (Fibre.standard p σ x) M)

/-- A dominant weight occurring in the shifted inducing character
gives a finite length induction by passage to a subquotient. -/
theorem Induced.realized [FiniteDimensional ℂ V] {F : RingOf (AllSlots q h)}
    {A : Virtual G} (hd : Fibre.Integral σ D) (hc : IsCharacter (Fibre.diagonal D) F)
    (H : Induced a σ D M) (hM : Series G M A) (hx : Antitone (remaining p x))
    (hm : (F * numerator blocks (offset p σ)).coeff x ≠ 0) : Realized G a σ x := by
  induction en : Module.finrank ℂ V using Nat.strong_induction_on generalizing V F M A with
  | h n ih =>
    rcases subsingleton_or_nontrivial V with hz|hn
    · have he : F = 0 := by
        apply moment_ext
        intro l
        rw [hc l,map_zero]
        have hh : operators (Fibre.diagonal D) l = 0 := LinearMap.ext fun _ ↦ hz.elim _ _
        rw [hh,map_zero]
      exact False.elim (hm (by simp [he]))
    obtain ⟨y,f,s,hy,hf,hs,hfs⟩ := hd.quotient p
    obtain ⟨N,φ,J,ho,he⟩ := H.quotient hf hfs hs
    have ht := ExactPair.kernel φ ho
    obtain ⟨B,C,hB,hC,_⟩ := ht.cut hM
    by_cases heq : y = x
    · subst y
      exact ⟨N,C,hC,⟨J⟩⟩
    obtain ⟨K⟩ := H.kernel J hf ht he
    have sur : Function.Surjective f := fun v ↦ ⟨s v,hfs v⟩
    have hlt : Module.finrank ℂ f.ker < n := by
      have hh := f.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr sur,finrank_top,en] at hh
      have hpos : 0 < Module.finrank ℂ (residualSpace p y).V := by
        obtain ⟨w,_,hw,_⟩ := (residual_simple hy).highest
        exact Module.finrank_pos_iff.mpr ⟨⟨w,0,hw⟩⟩
      omega
    refine ih _ hlt (hd.restrict hf.kernel)
      (Fibre.ker_character hf sur hc (Fibre.standard_character p σ y)) K hB ?_ rfl
    rw [sub_mul,fibre_numerator σ hy,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
      regular_coefficient (offset_regular p σ) (fun i j e h ↦ ((regular σ hy).2 i j e h).le)
        (regular σ hx),if_neg heq,sub_zero]
    exact hm

end Upq.Aq.Pf.Isotropic
end
