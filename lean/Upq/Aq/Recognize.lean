import Upq.Aq.Simple

/-! # Determination of a simple module by its coefficient action

Use simultaneous density on two inequivalent simple modules. The
projection onto either factor cannot preserve a nonzero graph. -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}

def diagonal (G : UnitaryPair p q) (X Y : Representations.{0} G.pair) :
    UEA p q →ₐ[ℂ] Module.End ℂ (X.V × Y.V) where
  toFun u := (rhoAction G X u).prodMap (rhoAction G Y u)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp
  commutes' := by intro c; ext <;> simp [Module.algebraMap_end_apply]

def joined (G : UnitaryPair p q) (X Y : Representations.{0} G.pair) :=
  Kernel.units (diagonal G X Y)

theorem joined_apply (i j : Index p q) (x : X.V) (y : Y.V) :
    joined G X Y i j (x,y) = (G.units X i j x,G.units Y i j y) := by
  rw [← units_eq,← units_eq G Y]
  rfl

theorem joined_CB (i j : Fin q) (x : X.V) (y : Y.V) :
    CB (joined G X Y) i j (x,y) =
      (CB (G.units X) i j x,CB (G.units Y) i j y) := by
  simp only [CB,LinearMap.sum_apply,Module.End.mul_apply,joined_apply]
  exact Prod.ext Prod.fst_sum Prod.snd_sum

variable (a : Coeff.Change (W G X) (W G Y) 0)

def graph : (W G X).V →ₗ[ℂ] (X.V × Y.V) :=
  (G.upperInvariants X).subtype.prod ((G.upperInvariants Y).subtype.comp a.e.toLinearMap)

theorem graph_apply (v : (W G X).V) : graph a v = (v.val,(a.e v).val) := rfl

theorem graph_fixed (w : X.V × Y.V) (hw : w ∈ LinearMap.range (graph a)) :
    FixedUpper (joined G X Y) w := by
  obtain ⟨v,rfl⟩ := hw
  intro i j
  rw [graph_apply,joined_apply,v.property i j,(a.e v).property i j]
  rfl

theorem graph_stable :
    Kernel.CoefficientsStable (joined G X Y) (LinearMap.range (graph a)) := by
  constructor
  · rintro i j _ ⟨x,rfl⟩
    refine ⟨(W G X).D i j x,?_⟩
    have he : (W G Y).D i j (a.e x) = a.e ((W G X).D i j x) := by
      simpa using a.lower i j x
    rw [graph_apply,← he,graph_apply,Axes.D,joined_apply]
    rfl
  · rintro i j _ ⟨x,rfl⟩
    refine ⟨B G X i j x,?_⟩
    have he : B G Y i j (a.e x) = a.e (B G X i j x) := by
      simpa only [add_zero,W_at_offset,map_neg,neg_inj] using a.poly (offset p q) i j x
    rw [graph_apply,← he,graph_apply,joined_CB]
    rfl

/-- Lemma 21.2. -/
theorem recognize (_hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (_hd : Y.IsHarishChandra) (hj : Y.IsIrreducible)
    (hn : Nontrivial (W G X).V) (a : Coeff.Change (W G X) (W G Y) 0) :
    Nonempty (X ≅ Y) := by
  by_contra h
  obtain ⟨x,hx⟩ := exists_ne (0 : (W G X).V)
  obtain ⟨u,hu,hv⟩ := CompactProduct.simultaneous_density G hi hj h x.val (a.e x).val
  have he : diagonal G X Y u (graph a x) = (x.val,0) := by
    change (rhoAction G X u x.val,rhoAction G Y u (a.e x).val) = _
    rw [hu,hv]
  obtain ⟨r,hr⟩ := Kernel.PBW.exhaustive u
  have hfix : FixedUpper (joined G X Y) (diagonal G X Y u (graph a x)) := by
    rw [he]
    intro i j
    rw [joined_apply,x.property i j,map_zero]
    rfl
  have hm := Kernel.PBW.fixed_mem_of_lift (ρ := diagonal G X Y) (graph_stable a) (graph_fixed a)
    (LinearMap.mem_range_self _ x) G.liftUpperAdjoint hr hfix
  rw [he] at hm
  obtain ⟨v,he'⟩ := hm
  have hf : v = x := Subtype.ext (congrArg Prod.fst he')
  subst v
  exact hx (a.e.injective ((show a.e x = 0 from Subtype.ext (congrArg Prod.snd he')).trans
    (map_zero a.e).symm))

end Upq.Aq
