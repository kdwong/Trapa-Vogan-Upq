import Upq.Aq.RealSeries

/-! # Compact multiplicity and evaluation in principal induction -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

open Representations
variable {M : Representations.{0} G.pair} {A : Virtual G}
  {L E : Multiset ℤ}

/-- Lift an occurring compact type through a composition series. -/
theorem outer_map (hs : Series G M A) (hm : mult G L E A ≠ 0) :
    ∃ F : ((typeOf p L).V ⊗[ℂ] (typeOf q E).V) →ₗ[ℂ] M.V,
      Compact.Intertwines (Compact.outer (typeOf p L) (typeOf q E)) (G.units M) F ∧ F ≠ 0 := by
  induction hs with
  | nil _ => exact False.elim (hm (map_zero _))
  | @cons X Y A Z i f hi hf _ _ ih =>
    by_cases h : mult G L E A = 0
    · rw [map_add,h,zero_add,mult_single] at hm
      have ho := (G.occurs_iff_positive _ Z.property.1 (compactType p q L E)).mpr
        (Nat.pos_of_ne_zero (fun e ↦ hm (by rw [e,Nat.cast_zero])))
      obtain ⟨F,hF,hne⟩ := Compact.outer_occurs Z.property.1
        (CompactWeights.simple p L) (CompactWeights.simple q E) ho
      obtain ⟨R,hR,hr⟩ := G.compactSection f hf
      refine ⟨R.comp F,hR.comp hF,fun hz ↦ hne (LinearMap.ext fun w ↦ ?_)⟩
      rw [← hr (F w),show R (F w) = 0 from DFunLike.congr_fun hz w,map_zero]
      rfl
    obtain ⟨F,hF,hne⟩ := ih h
    have hI : Compact.Intertwines (G.units Y) (G.units X) (linearMap i) :=
      fun _ _ ↦ (morphism_intertwines i).1 _ _
    exact ⟨(linearMap i).comp F,hI.comp hF,fun hz ↦ hne (LinearMap.ext fun w ↦ hi
      ((DFunLike.congr_fun hz w).trans (map_zero _).symm))⟩

def axes (hp : q+h = p) : Axial p q h := finSumFinEquiv.trans (finCongr hp)

theorem fibre_scalar (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) (i : Fin q)
    (v : (residualSpace p x).V) :
    Fibre.standard p σ x (pos i) (pos i) v + Fibre.standard p σ x (neg i) (neg i) v =
    (angular p x i : ℂ) • v := by
  rw [← angular_raw p σ x i,Int.cast_add,add_smul]
  simp [Fibre.standard,Fibre.inflate,Fibre.paired,pos,neg]

theorem Induced.frobenius (hp : q+h = p) (H : Induced (axes hp) σ (Fibre.standard p σ x) M)
    (hs : Series G M A) (hm : mult G L E A ≠ 0) :
    ∃ T, Covariant hp (angular p x) (typeOf p L) (typeOf q E) (residualSpace p x) T ∧ T ≠ 0 := by
  obtain ⟨F,hF,hn⟩ := outer_map hs hm
  let f := H.ev.comp F
  have he : LeviMap (axes hp) (Compact.outer (typeOf p L) (typeOf q E)) (Fibre.standard p σ x) f :=
    H.levi.comp hF
  refine ⟨TensorProduct.curry f,⟨?_,?_⟩,?_⟩
  · intro i v w
    have h := he.paired i (v ⊗ₜ[ℂ] w)
    rw [map_add,fibre_scalar] at h
    exact h
  · exact fun i j v w ↦ he.residual i j (v ⊗ₜ[ℂ] w)
  intro hz
  apply hn
  apply H.unique (Compact.outer_rational (CompactWeights.simple _ _).rational
    (CompactWeights.simple _ _).rational) hF (fun _ _ ↦ (map_zero _).symm)
  rw [LinearMap.comp_zero]
  exact TensorProduct.ext' fun v w ↦ DFunLike.congr_fun (DFunLike.congr_fun hz v) w


end Upq.Aq.Pf.Isotropic
end
