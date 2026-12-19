import Holant.ClassicalScanAt

/-!
# Replacement at either end of a physical edge

The reverse operation is invertible on profiles. Thus a deterministic
choice made at a target incidence gives exactly the chosen change there.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {t : N.Sources}

def Profile.Screened (W : N.Profile p) (A : Audience α D) (R : ∀ p, Placement α D (B p)) :=
  RegisterAt A (R p) S (N.position p) (N.active p) W.E ∧
    W.L.Ready (Grid.allowed (N.position p) S A (R p))

theorem Profile.Screened.reverse {W : N.Profile t.val} (h : W.Screened A R)
    (ha : A.DualAt (R t.val) (R (N.σ t.val)) (N.e t.val)) :
    (W.reverse (t := t)).Screened A R := by
  refine ⟨?_,h.2.turn (fun _ => rfl) (N.dual t.val) ha⟩
  rw [← N.active_dual]
  exact h.1.turn (N.dual t.val) ha

theorem Profile.by_entries {U W : N.Profile p}
    (hJ : U.J = W.J) (hL : HEq U.labels W.labels)
    (hE : HEq U.E W.E) (hI : U.L.I = W.L.I)
    (hP : HEq U.L.positions W.L.positions)
    (hT : HEq U.L.T W.L.T) (hD : HEq U.L.dim W.L.dim)
    (hV : HEq U.L.V W.L.V) : U = W := by
  rcases U with @⟨J,l,E,@⟨I,ops,eq,T,d,k,n,V,hu,hp⟩,hs,hg,hc⟩
  rcases W with @⟨J',l',E',@⟨I',ops',eq',T',d',k',n',V',hu',hp'⟩,hs',hg',hc'⟩
  change J = J' at hJ
  subst J'
  change HEq l l' at hL
  cases eq_of_heq hL
  change HEq E E' at hE
  cases eq_of_heq hE
  change I = I' at hI
  subst I'
  change HEq ops ops' at hP
  cases eq_of_heq hP
  change HEq T T' at hT
  cases eq_of_heq hT
  change HEq d d' at hD
  cases eq_of_heq hD
  change HEq V V' at hV
  cases eq_of_heq hV
  cases Subsingleton.elim eq eq'
  cases Subsingleton.elim k k'
  rfl

theorem Profile.Screened.back {W : N.Profile (N.σ t.val)} (h : W.Screened A R)
    (ha : A.DualAt (R (N.σ t.val)) (R t.val) (N.e t.val).symm) :
    ∃ U : N.Profile t.val, U.Screened A R ∧ U.reverse (t := t) = W := by
  let e := (N.e t.val).symm
  have hD := dual_order (N.dual t.val).inverse
  rw [double_dual] at hD
  let F := fun i => mirror e (W.E i)
  let L : Grid F := W.L.turn (e := e) (fun _ => rfl)
  have hr : RegisterAt A (R t.val) S (N.position t.val) (N.active t.val) F := by
    have hh := h.1.turn hD ha
    rw [← N.active_dual,mirror_back] at hh
    exact hh
  have hg : L.Ready (Grid.allowed (N.position t.val) S A (R t.val)) :=
    h.2.turn (fun _ => rfl) hD ha
  let U : N.Profile t.val :=
    ⟨W.J,F,L,hr.toPanel,fun s => (hg.all (Grid.allowed_test hr) s).1,
      W.capacity.trans_eq (Fintype.card_congr e)⟩
  refine ⟨U,⟨hr,hg⟩,Profile.by_entries rfl HEq.rfl ?_ rfl HEq.rfl HEq.rfl HEq.rfl ?_⟩
  · apply heq_of_eq
    change (fun i => mirror (N.e t.val) (mirror e (W.E i))) = W.E
    exact funext fun i => mirror_back e (W.E i)
  apply heq_of_eq
  change (fun j => Sites.reverse (N.e t.val) (Sites.reverse e (W.L.V j))) = W.L.V
  funext j
  ext i y
  simp [Sites.reverse,e]

end Sites

end Holant.Pauli

