import Upq.Aq.CompactCochain
import Upq.Aq.Centralizer

/-! # Upper invariants and operators commuting with the upper algebra -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

open CategoryTheory Representations UniversalEnvelopingAlgebra
namespace Invariant
variable {X Y Z : Representations.{0} G.pair} {u : UEA p q}

def op (X : Representations.{0} G.pair) (hu : Commutes u) : Module.End ℂ (G.upperInvariants X) :=
  (rhoAction G X u).restrict (by
    intro v hv i j
    have he := hu _ (rhoAction G X) i j
    rw [units_eq] at he
    rw [commutator_eq he,hv i j,map_zero,LinearMap.zero_apply,zero_add])

def push (f : X ⟶ Y) : G.upperInvariants X →ₗ[ℂ] G.upperInvariants Y :=
  (linearMap f).restrict (by
    intro v hv i j
    have he : linearMap f (G.units X (.inl i) (.inl j) v) =
        G.units Y (.inl i) (.inl j) (linearMap f v) := (morphism_intertwines f).1 _ _
    exact he.symm.trans ((congrArg (linearMap f) (hv _ _)).trans (map_zero _)))

theorem natural (f : X ⟶ Y) (hu : Commutes u) (v : G.upperInvariants X) :
    push f (op X hu v) = op Y hu (push f v) := Subtype.ext (map_rho _ _ _)

theorem push_injective (f : X ⟶ Y) [Mono f] : Function.Injective (push f) :=
  fun _ _ h ↦ Subtype.ext (injective_of_mono f (congrArg Subtype.val h))

/-- The compact generalized inverse preserves upper invariants. -/
theorem lift_range (f : X ⟶ Y) (v : G.upperInvariants Y)
    (hv : v.val ∈ LinearMap.range (linearMap f)) : ∃ x, push f x = v := by
  obtain ⟨L,hL,hs⟩ := G.compactLift f
  refine ⟨⟨L v,?_⟩,Subtype.ext (hs v hv)⟩
  intro i j
  exact (hL ⟨(.inl i,.inl j),rfl⟩ v).symm.trans ((congrArg L (v.property i j)).trans (map_zero L))

theorem onto (f : X ⟶ Y) [Epi f] : Function.Surjective (push f) :=
  fun y ↦ lift_range f y (surjective_of_epi f y.val)

theorem exact (D : ShortComplex (Representations.{0} G.pair)) (hD : D.Exact)
    (v : G.upperInvariants D.X₂) : push D.g v = 0 ↔ ∃ x, push D.f x = v := by
  constructor
  · intro hv
    apply lift_range D.f
    rw [(shortComplex_exact_iff_range D).mp hD]
    exact congrArg Subtype.val hv
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (LinearMap.congr_fun (congrArg linearMap D.zero) x.val)

/-! ## Passing to upper invariants commutes with cohomology and the centralizer -/

set_option maxHeartbeats 700000 in
theorem cohomology (D : ShortComplex (Representations.{0} G.pair)) (e : Y ≅ D.homology) :
    ∃ Q : G.upperInvariants D.X₂ →ₗ[ℂ] G.upperInvariants Y,
      (∀ w, ∃ y, push D.g y = 0 ∧ Q y = w) ∧
      (∀ y, push D.g y = 0 → (Q y = 0 ↔ ∃ t, push D.f t = y)) ∧
      ∀ (u : UEA p q) (hu : Commutes u) y, push D.g y = 0 →
        Q (op D.X₂ hu y) = op Y hu (Q y) := by
  let i := push (G := G) D.iCycles
  let π := push (G := G) (D.homologyπ ≫ e.inv)
  obtain ⟨b,hb⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (push_injective D.iCycles))
  have he (x) : π.comp b (i x) = π x := congrArg π (LinearMap.congr_fun hb x)
  have hc (y) : push D.g y = 0 ↔ ∃ x, i x = y := by
    let T := ShortComplex.mk D.iCycles D.g D.iCycles_g
    exact Invariant.exact T (T.exact_of_f_is_kernel D.cyclesIsKernel) y
  refine ⟨π.comp b,?_,?_,?_⟩
  · intro w
    obtain ⟨x,hx⟩ := onto (D.homologyπ ≫ e.inv) w
    exact ⟨i x,(hc _).mpr ⟨x,rfl⟩,(he x).trans hx⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := (hc y).mp hy
    rw [he]
    let T := ShortComplex.mk D.toCycles D.homologyπ D.toCycles_comp_homologyπ
    change push e.inv (push D.homologyπ x) = 0 ↔ _
    rw [(push_injective e.inv).eq_iff' (map_zero (push e.inv)),
      Invariant.exact T (T.exact_of_g_is_cokernel D.homologyIsCokernel) x]
    refine exists_congr fun t ↦ ?_
    have hi : i (push D.toCycles t) = push D.f t :=
      Subtype.ext (LinearMap.congr_fun (congrArg linearMap D.toCycles_i) t.val)
    rw [← hi,(push_injective D.iCycles).eq_iff]
  · intro u hu y hy
    obtain ⟨x,rfl⟩ := (hc y).mp hy
    have hn : op D.X₂ hu (i x) = i (op D.cycles hu x) := (natural D.iCycles hu x).symm
    exact (congrArg (π.comp b) hn).trans ((he _).trans
      ((natural (D.homologyπ ≫ e.inv) hu x).trans (congrArg (op Y hu) (he x).symm)))

/-! ## Invariant cycles in an arbitrary cochain complex -/

abbrev Complex (G : UnitaryPair p q) := CochainComplex (Representations.{0} G.pair) ℕ

theorem cochains (K : Complex G) (n : ℕ) (e : Y ≅ K.homology n) :
    ∃ Q : G.upperInvariants (K.X n) →ₗ[ℂ] G.upperInvariants Y,
      (∀ w, ∃ y, push (K.d n (n+1)) y = 0 ∧ Q y = w) ∧
      (∀ y, push (K.d n (n+1)) y = 0 → (Q y = 0 ↔ ∃ t, push (K.d (n-1) n) t = y)) ∧
      ∀ (u : UEA p q) (hu : Commutes u) y, push (K.d n (n+1)) y = 0 →
        Q (op (K.X n) hu y) = op Y hu (Q y) := by
  have hn : (ComplexShape.up ℕ).prev n = n-1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  exact cohomology (K.sc' (n-1) n (n+1)) (e ≪≫ K.homologyIsoSc' _ n _ hn (CochainComplex.next ℕ n))

end Invariant
end Upq.Aq

end
