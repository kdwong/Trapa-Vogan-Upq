import Upq.Aq.CyclicFactor
import Upq.Aq.ExteriorTensor

/-! # Infinitesimal characters of constituents and Euler classes -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {M : Representations.{0} G.pair}

theorem single_iso {U V : SimpleObject G} (h : singletonClass G U = singletonClass G V) :
    Nonempty (U.val ≅ V.val) := by
  have he : (Quot.mk _ U : Class G) = Quot.mk _ V :=
    Finsupp.single_left_injective (one_ne_zero : (1:ℤ) ≠ 0) h
  exact Quotient.exact (s := Setoid.comap Subtype.val
    (CategoryTheory.isIsomorphicSetoid (Representations.{0} G.pair))) (a := U) (b := V) he

theorem supported_of_spectrum {A : Virtual G} {L : Multiset ℤ}
    (hs : Series G M A) (h : Spectrum G M L) : Supported A L := by
  induction hs with
  | nil => exact fun _ hn ↦ False.elim (hn rfl)
  | @cons X Y B U i f hi hf _ _ ih =>
    intro V hv
    by_cases e : (Quot.mk _ U : Class G) = Quot.mk _ V
    · obtain ⟨g⟩ := single_iso (G := G) (U := U) (V := V)
        (by rw [singletonClass,singletonClass,e])
      apply Multiplicities.restrict_spectrum g.inv (injective_of_mono g.inv)
      obtain ⟨b,hb,hc⟩ := h
      exact ⟨b,hb,Central.row_iff.mpr ((Central.row_iff.mp hc).of_surjective
        (linearMap f) hf (Invariant.map_rho f))⟩
    exact ih (Multiplicities.restrict_spectrum i hi h) V (by
      simpa [singletonClass,Finsupp.single_apply,e,Ne.symm e] using hv)

theorem EulerClass.supported {D : ℕ → Representations.{0} G.pair} {d : ℕ}
    {A : Virtual G} {L : Multiset ℤ}
    (h : EulerClass G D d A) (hs : ∀ j, Spectrum G (D j) L) : Supported A L := by
  obtain ⟨n,_,B,hB,_,rfl⟩ := h
  intro V hv
  by_contra hn
  apply hv
  rw [Finsupp.finsetSum_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [Finsupp.smul_apply,show B j (Quot.mk _ V) = 0 from
    by_contra fun h ↦ hn (supported_of_spectrum (hB j) (hs j) V h),smul_zero]

end Upq.Aq.Pf
end
