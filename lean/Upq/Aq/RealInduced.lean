import Upq.Aq.CompactExtension
import Upq.Aq.IsotropicRoots

/-! # Principal induction characterized by evaluation at the identity -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

/-- Equivariance under the paired circles and the remaining unitary factor. -/
structure LeviMap (a : Axial p q h) (E : Compact.Action p q W) (D : Units q h V)
    (f : W →ₗ[ℂ] V) : Prop where
  paired : ∀ i w, f (E (a.upper i) (a.upper i) w + E (.inr i) (.inr i) w) =
      D (pos i) (pos i) (f w) + D (neg i) (neg i) (f w)
  residual : ∀ i j w, f (E (a.extra i) (a.extra j) w) = D (rest i) (rest j) (f w)

theorem LeviMap.comp {S : Compact.Action p q U} {g : W →ₗ[ℂ] V} {f : U →ₗ[ℂ] W}
    (hg : LeviMap a E D g) (hf : Compact.Intertwines S E f) :
    LeviMap a S D (g.comp f) := by
  constructor
  · intro i w
    rw [LinearMap.comp_apply,map_add,hf ⟨(a.upper i,a.upper i),rfl⟩,hf ⟨(.inr i,.inr i),rfl⟩]
    exact hg.paired i (f w)
  intro i j w
  rw [LinearMap.comp_apply,hf ⟨(a.extra i,a.extra j),rfl⟩]
  exact hg.residual i j (f w)

theorem LeviMap.post {g : V →ₗ[ℂ] U} {f : W →ₗ[ℂ] V}
    (hf : LeviMap a E D f) (hg : Fibre.OnLevi D R g) :
    LeviMap a E R (g.comp f) := by
  constructor
  · intro i w
    rw [LinearMap.comp_apply,hf.paired,map_add]
    exact congrArg₂ (· + ·) (hg.lines (.inl i) (f w)) (hg.lines (.inr i) (f w))
  intro i j w
  simp only [LinearMap.comp_apply,hf.residual,hg.remaining]

/-- The differentiated transformation law for the inducing parabolic
and Frobenius reciprocity for restriction to the maximal compact group. -/
structure Induced (a : Axial p q h) (σ : Perm (Fin q)) (D : Units q h V)
    {G : UnitaryPair p q} (M : Representations.{0} G.pair) where
  ev : M.V →ₗ[ℂ] V
  covariant : Fibre.Map σ (a.units G M) D ev
  compact : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (E : Compact.Action p q W), Compact.Rational E → ∀ f : W →ₗ[ℂ] V, LeviMap a E D f →
    ∃! S : W →ₗ[ℂ] M.V, Compact.Intertwines E (G.units M) S ∧ ev.comp S = f

namespace Induced
variable (H : Induced a σ D M)

set_option maxHeartbeats 600000 in
theorem levi_of_covariant {g : M.V →ₗ[ℂ] V} (hg : Fibre.Map σ (a.units G M) D g) : LeviMap a (G.units M) D g := by
  constructor
  · intro i w
    change g (M.action (Axial.E G (a.upper i) (a.upper i)) w +
      M.action (Axial.E G (.inr i) (.inr i)) w) = _
    rw [← LinearMap.add_apply,← map_add,a.paired_axis,map_add,LinearMap.add_apply,map_add]
    exact congrArg₂ (· + ·) (hg (pos i) (pos i) le_rfl w)
      (hg (neg i) (neg i) le_rfl w)
  intro i j w
  change g (M.action (Axial.E G (a.extra i) (a.extra j)) w) = _
  rw [← a.extra_extra]
  exact hg (rest i) (rest j) le_rfl w

theorem levi : LeviMap a (G.units M) D H.ev := levi_of_covariant H.covariant

theorem lift (he : Compact.Rational E) (f : W →ₗ[ℂ] V) (hf : LeviMap a E D f) :
    ∃! S : W →ₗ[ℂ] M.V, Compact.Intertwines E (G.units M) S ∧ H.ev.comp S = f := by
  refine he.extend H.ev f ?_
  intro L _ hs
  exact H.compact L _ (hs.rational he) _ (hf.comp hs.inclusion)

theorem unique (he : Compact.Rational E) {f g : W →ₗ[ℂ] M.V}
    (hf : Compact.Intertwines E (G.units M) f) (hg : Compact.Intertwines E (G.units M) g)
    (e : H.ev.comp f = H.ev.comp g) : f = g :=
  (H.lift he _ (H.levi.comp hg)).unique ⟨hf,e⟩ ⟨hg,rfl⟩

theorem faithful {S : Submodule ℂ M.V} (hs : Compact.Stable (G.units M) S)
    (hz : S ≤ LinearMap.ker H.ev) {v : M.V} (hv : v ∈ S) : v = 0 := by
  obtain ⟨L,hl,ht,hf⟩ := (G.differential_decomposition M).1.finite v
  have hu : Compact.Stable (G.units M) (L ⊓ S) :=
    fun i j h w hw ↦ ⟨ht i j h w hw.1,hs i j h w hw.2⟩
  let := Submodule.finiteDimensional_of_le (show L ⊓ S ≤ L from inf_le_left)
  have h := H.unique (hu.rational (G.differential_decomposition M).1) hu.inclusion
    (g := 0) (fun _ _ ↦ (map_zero _).symm) (LinearMap.ext fun x ↦
      (LinearMap.mem_ker.mp (hz x.property.2)).trans (map_zero H.ev).symm)
  exact DFunLike.congr_fun h ⟨v,hl,hv⟩

end Induced


end Upq.Aq.Pf.Isotropic
end
