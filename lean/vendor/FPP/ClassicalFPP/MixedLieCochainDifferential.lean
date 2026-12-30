import ClassicalFPP.MixedLieCochain

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W N T V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]

private abbrev reindexCochain {r s : ℕ} (h : r = s) :
    Cochain W V r ≃ₗ[ℂ] Cochain W V s := AlternatingMap.domDomCongrₗ ℂ (finCongr h)

private theorem reindexCochain_inverse {r s : ℕ} (h : r = s) (f : Cochain W V r) :
    reindexCochain h.symm (reindexCochain h f) = f := by
  subst h
  rfl

private theorem insert_reindexCochain {r s : ℕ} (h : r = s) (x : W)
    (f : Cochain W V (r + 1)) :
    insert x (reindexCochain (congrArg Nat.succ h) f) =
      reindexCochain h (insert x f) := by
  subst h
  rfl

private theorem differential_reindexCochain
    (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    {r s : ℕ} (h : r = s) (f : Cochain W V r) :
    differential ρ b s (reindexCochain h f) =
      reindexCochain (congrArg Nat.succ h) (differential ρ b r f) := by
  subst h
  rfl

private theorem lieDerivative_reindexCochain
    (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    {r s : ℕ} (h : r = s) (x : W) (f : Cochain W V r) :
    lieDerivative ρ b x s (reindexCochain h f) =
      reindexCochain h (lieDerivative ρ b x r f) := by
  subst h
  rfl

private theorem eq_of_insert_eq {r : ℕ} {f g : Cochain W V (r + 1)}
    (h : ∀ x, insert x f = insert x g) : f = g := by
  apply AlternatingMap.ext
  intro v
  simpa only [insert_apply, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, Fin.cons_self_tail]
    using congrArg (fun u : Cochain W V r ↦ u (Fin.tail v)) (h (v 0))

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the infinitesimal action on the mixed restriction has been identified,
the Cartan formula identifies its projected coboundary. -/
theorem mixedCochainRestriction_differential (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W)
    (L : Submodule ℂ W) (hL : ∀ x, i x ∈ L) (c : ℕ)
    (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (ρ₀ : N →ₗ[ℂ] Module.End ℂ ((⋀[ℂ]^c T) →ₗ[ℂ] V)) (b₀ : N →ₗ[ℂ] N →ₗ[ℂ] N)
    (hsk : ∀ x y, b y x = -b x y) (hsk₀ : ∀ x y, b₀ y x = -b₀ x y)
    (hAct : ∀ (r : ℕ) (x : N) (f : Cochain W V (r + c)),
      f ∈ transverseCochainFiltration L (r + c) c →
      mixedCochainRestriction i j r c (lieDerivative ρ b (i x) (r + c) f) =
        lieDerivative ρ₀ b₀ x r (mixedCochainRestriction i j r c f))
    (a : ℕ) (f : Cochain W V (a + c))
    (hf : f ∈ transverseCochainFiltration L (a + c) c) :
    mixedCochainRestriction i j (a + 1) c
      (reindexCochain (Nat.add_right_comm a 1 c).symm (differential ρ b (a + c) f)) =
        differential ρ₀ b₀ a (mixedCochainRestriction i j a c f) := by
  have hInsert (r : ℕ) (x : N) (u : Cochain W V (r + c + 1)) :
      insert x (mixedCochainRestriction i j (r + 1) c
        (reindexCochain (Nat.add_right_comm r 1 c).symm u)) =
      mixedCochainRestriction i j r c (insert (i x) u) := by
    rw [insert_mixedCochainRestriction]
    change mixedCochainRestriction i j r c (insert (i x)
      (reindexCochain (Nat.add_right_comm r 1 c)
        (reindexCochain (Nat.add_right_comm r 1 c).symm u))) = _
    rw [reindexCochain_inverse]
  induction a with
  | zero =>
    apply eq_of_insert_eq
    intro x
    rw [hInsert, cartan_zero]
    have hi : insert (i x) (differential ρ b (0 + c) f) =
        lieDerivative ρ b (i x) (0 + c) f := by
      cases c with
      | zero => exact cartan_zero ρ b (i x) f
      | succ c =>
        change insert (i x) (differential ρ b ((0 + c) + 1) f) =
          lieDerivative ρ b (i x) ((0 + c) + 1) f
        have hz := insert_mem_transverseCochainFiltration L (hL x) (n := 0 + c) hf
        rw [transverseCochainFiltration_eq_bot_of_gt L
          (show 0 + c < c + 1 by simpa only [Nat.zero_add] using Nat.lt_succ_self c),
          Submodule.mem_bot] at hz
        have hc := cartan (n := 0 + c) ρ b hsk (i x) f
        rw [show insert (n := 0 + c) (i x) f = 0 from hz, map_zero, add_zero] at hc
        exact hc
    rw [hi, hAct _ _ _ hf]
  | succ a ih =>
    apply eq_of_insert_eq
    intro x
    rw [hInsert]
    let h : a + 1 + c = a + c + 1 := Nat.add_right_comm a 1 c
    let u := reindexCochain h f
    let v := insert (i x) u
    have hu : reindexCochain h.symm u = f := reindexCochain_inverse h f
    have hv : v ∈ transverseCochainFiltration L (a + c) c :=
      insert_mem_transverseCochainFiltration L (hL x)
        (domDomCongr_mem_transverseCochainFiltration L (finCongr h) hf)
    have h₁ :
        reindexCochain h.symm (insert (i x) (differential ρ b (a + c + 1) u)) =
          insert (i x) (differential ρ b (a + 1 + c) f) := by
      rw [← insert_reindexCochain h.symm, ← differential_reindexCochain ρ b h.symm, hu]
    have h₂ : reindexCochain h.symm (lieDerivative ρ b (i x) (a + c + 1) u) =
        lieDerivative ρ b (i x) (a + 1 + c) f := by
      rw [← lieDerivative_reindexCochain ρ b h.symm, hu]
    have he := congrArg (fun z : Cochain W V (a + c + 1) ↦
      mixedCochainRestriction i j (a + 1) c (reindexCochain h.symm z)) (cartan ρ b hsk (i x) u)
    simp only [map_add, h₁, h₂] at he
    change _ + mixedCochainRestriction i j (a + 1) c
      (reindexCochain h.symm (differential ρ b (a + c) v)) = _ at he
    have h₃ : mixedCochainRestriction i j a c v =
        insert x (mixedCochainRestriction i j (a + 1) c f) :=
      (insert_mixedCochainRestriction i j a c x f).symm
    rw [ih v hv, hAct _ _ _ hf, h₃] at he
    exact add_right_cancel (he.trans (cartan ρ₀ b₀ hsk₀ x (mixedCochainRestriction i j (a + 1) c f)).symm)

end ClassicalFPP.LieCochain
