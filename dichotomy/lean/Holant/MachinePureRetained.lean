import Holant.MachinePureFactor

/-!
# Retaining registered pairs

Registration may propagate through a pure pair. A permitted retained
set contains every unpaired slot and both or neither endpoints of each
pair. Its complement is canonically the pairs sent to the cycle solver.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready
open Bundle
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I}

structure Retained (h : Ready f) (s : Finset I) : Prop where
  free : ∀ i, h.Free i → i ∈ s
  pairs : ∀ p : h.Pairs, p.val.1 ∈ s ↔ p.val.2 ∈ s

abbrev Taken (h : Ready f) (s : Finset I) := {p : h.Pairs // p.val.1 ∈ s}
abbrev LeftOut (h : Ready f) (s : Finset I) := {p : h.Pairs // p.val.1 ∉ s}

namespace Retained
variable (r : h.Retained s)

def endAt (p : h.LeftOut s) (b : Bool) : ↥(sᶜ) :=
  ⟨h.tip p.val b,Finset.mem_compl.mpr (by
    cases b
    · exact p.property
    exact fun t => p.property ((r.pairs p.val).mpr t))⟩

def outside : h.LeftOut s × Bool ≃ ↥(sᶜ) :=
  Equiv.ofBijective (fun q => r.endAt q.1 q.2) (by
    constructor
    · rintro ⟨p,a⟩ ⟨q,b⟩ e
      have v := h.tips (p := p.val) (q := q.val) (a := a) (b := b) (congrArg Subtype.val e)
      exact Prod.ext (Subtype.ext v.1) v.2
    · rintro ⟨i,hi⟩
      obtain ⟨z,rfl⟩ := h.slots.surjective i
      rcases z with z|⟨p,_|_⟩
      · exact (Finset.mem_compl.mp hi (r.free _ z.property)).elim
      · exact ⟨(⟨p,Finset.mem_compl.mp hi⟩,false),rfl⟩
      · exact ⟨(⟨p,fun t => Finset.mem_compl.mp hi ((r.pairs p).mp t)⟩,true),rfl⟩)

variable [∀ i, DecidableEq (D i)] (Q : h.Family) (z : Config D)

def registered (x : Slice D s) : ℂ :=
  h.residual Q z (fun i => x ⟨i.val,r.free _ i.property⟩) *
  ∏ p : h.Taken s, (Q p.val).W (x ⟨p.val.val.1,p.property⟩)
    (x ⟨p.val.val.2,(r.pairs _).mp p.property⟩)

def pure (x : Slice D sᶜ) : ℂ :=
  ∏ p : h.LeftOut s, (Q p.val).W (x (r.endAt p false)) (x (r.endAt p true))

theorem product (hz : f z ≠ 0) (a : Config D) :
    f a = r.registered Q z ((view D s).read a) * r.pure Q ((view D sᶜ).read a) := by
  rw [h.factorization Q hz a,registered,pure,mul_assoc]
  exact congrArg (_ * ·)
    (Fintype.prod_subtype_mul_prod_subtype (fun p : h.Pairs => p.val.1 ∈ s)
      (fun p => (Q p).W (a p.val.1) (a p.val.2))).symm

theorem live (hz : f z ≠ 0) : r.registered Q z ((view D s).read z) ≠ 0 ∧
    r.pure Q ((view D sᶜ).read z) ≠ 0 :=
  mul_ne_zero_iff.mp ((r.product Q z hz z).symm.trans_ne hz)

end Retained
end Holant.Pauli.Change.Ready
