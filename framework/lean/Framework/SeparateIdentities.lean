import Framework.FreeValue
import Framework.RawInstances

/-! Split the vertices into the original input list and the implicit identities. After quotienting the edge variables, the original ordered slots form a wiring with no implicit vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FreeLoops
open Plans

open scoped Classical
variable {V H E D : Type} (F : Alphabet D)

def mixed (H : Type) (l : V → Fin F.count) : V ⊕ H → F.Label :=
  Sum.elim (some ∘ l) (fun _ => none)

variable {l : V → Fin F.count} (p : Layout F.degree (mixed F H l) E)

def gather : Slots F.degree (mixed F H l) ≃ Slots F.arity l ⊕ H × Bool :=
  (Equiv.sumSigmaDistrib (fun v => Fin (F.degree (mixed F H l v)))).trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sigmaEquivProd H (Fin 2)).trans
      (Equiv.prodCongr (Equiv.refl H) finTwoEquiv)))

def ends : Ends (Slots F.arity l) H E := (gather F (l := l)).symm.trans p

variable [Fintype V] [Fintype H] [Fintype E]

def shorten : Wiring F.arity V (Live (ends F p)) Empty :=
  wiring (l := l) (r := F.arity) (reduced (ends F p))

variable [Fintype D] [DecidableEq D] [DecidableEq E]

def originalWeight (x : Slots F.arity l → D) : ℂ := ∏ v, F.entry (l v) (fun j => x ⟨v,j⟩)

theorem contracted [Fintype (Live (ends F p))] [Fintype (Dropped (ends F p))]
    [DecidableEq (Live (ends F p))] :
    (wiring p).eval F.table Empty.elim=
      (Fintype.card D : ℂ)^Fintype.card (Dropped (ends F p)) *
        (shorten F p).eval F.entry Empty.elim := by
  refine Eq.trans ?_ (suppress (ends F p) (originalWeight F (l := l)))
  apply Finset.sum_congr rfl
  intro z _
  rw [Wiring.term,Fintype.prod_sum_type]
  rfl

theorem all_original :
    ∃ (v m n : ℕ) (G : Wiring F.arity (Fin v) (Fin m) Empty),
      v ≤ Fintype.card V ∧ m+n ≤ Fintype.card E ∧
        (wiring p).eval F.table Empty.elim =
          (Fintype.card D : ℂ)^n * G.eval F.entry Empty.elim := by
  let _ := Fintype.ofFinite (Live (ends F p))
  let _ := Fintype.ofFinite (Dropped (ends F p))
  let a := (Fintype.equivFin V).symm
  let b := Fintype.equivFin (Live (ends F p))
  refine ⟨_,_,_,(shorten F p).rename a b,le_rfl,small (ends F p),?_⟩
  rw [Wiring.eval_rename,contracted]

end Holant.Framework.FreeLoops
