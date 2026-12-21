import Framework.SilentVertices

/-! For an arbitrary layout separate the genuine vertices from the nullary ones. Relabeling and erasure preserve the value and reduce the vertex count. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open Structure

variable {I V E D : Type} {r : I → ℕ}

theorem contracted {J : Type} [Fintype J] [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
    {l : V → I} (p : Layout (degree r) (extra J l) E) (f : (i : I) → Tensor D (r i)) :
    ∃ q : Layout r l E, (wiring p).eval (raw f) Empty.elim=(wiring q).eval f Empty.elim := by
  let q := (old J r l).trans p
  have h : augment J q=p := by ext <;> simp [augment,q]
  exact ⟨q,h ▸ augment_eval J q f⟩

abbrev Kept (l : V → Option I) := {v : V // (l v).isSome}
abbrev Dropped (l : V → Option I) := {v : V // ¬(l v).isSome}
def named (l : V → Option I) (v : Kept l) := (l v.val).get v.property

theorem split {l : V → Option I} :
    l ∘ (Equiv.sumCompl (fun v => (l v).isSome))=extra (Dropped l) (named l) := by
  funext v
  cases v with
  | inl j => exact (Option.some_get j.property).symm
  | inr j => exact Option.not_isSome_iff_eq_none.mp j.property

theorem remove {l : V → Option I} [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
    (p : Layout (degree r) l E) (f : (i : I) → Tensor D (r i)) :
    ∃ q : Layout r (named l) E, (wiring p).eval (raw f) Empty.elim=(wiring q).eval f Empty.elim := by
  let e : Kept l ⊕ Dropped l ≃ V := Equiv.sumCompl _
  let w := (wiring p).rename e (Equiv.refl E)
  have k : w.label=extra (Dropped l) (named l) := split
  rw [← Wiring.eval_rename _ _ e (Equiv.refl E)]
  change ∃ q : Layout r (named l) E, w.eval (raw f) Empty.elim=(wiring q).eval f Empty.elim
  generalize w = g at k ⊢
  obtain ⟨a,b⟩ := g
  change a=_ at k
  subst a
  rw [← layout (⟨_,b⟩ : Wiring (degree r) (Kept l ⊕ Dropped l) E Empty)]
  exact contracted _ _

end Holant.Framework.Plans
